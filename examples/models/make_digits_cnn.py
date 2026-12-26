#!/usr/bin/env python3
"""Trains the small floating-point network of ``digits_cnn.json``, which ``integer_cnn.py`` turns
into 8-bit integers. Needs numpy; about two minutes. All data are invented: the images are drawn by
``digit`` from the letters of ``FONT``.

A convolution (4 channels) with ReLU6, a depthwise and a pointwise convolution with a residual
connection, an average pooling, a convolution (8 channels) and a dense layer: ten classes. Half of
the training steps use images changed to mislead the network, so that a small change of an image
seldom changes its class.

Usage:
    python3 make_digits_cnn.py          # writes digits_cnn.json beside this file
"""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np

#: The digits 0 to 9, 7 rows of 5 pixels each.
FONT = ["01110 10001 10011 10101 11001 10001 01110", "00100 01100 00100 00100 00100 00100 01110",
        "01110 10001 00001 00010 00100 01000 11111", "11111 00010 00100 00010 00001 10001 01110",
        "00010 00110 01010 10010 11111 00010 00010", "11111 10000 11110 00001 00001 10001 01110",
        "00110 01000 10000 11110 10001 10001 01110", "11111 00001 00010 00100 01000 01000 01000",
        "01110 10001 10001 01110 10001 10001 01110", "01110 10001 10001 01111 00001 00010 01100"]
SIZE, CHANNELS, DEEP, CLASSES = 8, 4, 8, 10
STEPS, BATCH, RATE, SEED = 2500, 64, 2e-3, 1
NOISE, CHANGE, MOVES = 0.12, 0.08, 3


def digit(k, down, right, light):
    """The digit ``k`` on an 8 x 8 image, moved, of brightness ``light``."""
    x = np.zeros((SIZE, SIZE))
    x[down:down + 7, right:right + 5] = [[light * int(c) for c in r] for r in FONT[k].split()]
    return x


def images(n, rng):
    """Images with noise, and their digits."""
    y = rng.integers(0, CLASSES, n)
    x = np.stack([digit(k, rng.integers(0, 2), rng.integers(0, 4), rng.uniform(0.6, 1))
                  for k in y])
    return np.clip(x + rng.normal(0, NOISE, x.shape), 0, 1)[:, None], y


class Conv:
    """A 2-D convolution with its gradient."""

    def __init__(self, inputs, outputs, k, pad, groups, rng, scale=1.0):
        fan = inputs // groups * k * k
        self.W = scale * rng.normal(0, np.sqrt(2 / fan), (outputs, inputs // groups, k, k))
        self.b, self.k, self.pad, self.groups = np.zeros(outputs), k, pad, groups

    def __call__(self, x):
        p, k, g = self.pad, self.k, self.groups
        self.x = np.pad(x, ((0, 0), (0, 0), (p, p), (p, p)))
        w = np.lib.stride_tricks.sliding_window_view(self.x, (k, k), (2, 3))
        n, c, h, v = w.shape[:4]
        self.w = w.reshape(n, g, c // g, h, v, k, k)
        K = self.W.reshape(g, -1, c // g, k, k)
        y = np.einsum("ngchwij,gocij->ngohw", self.w, K, optimize=True)
        return y.reshape(n, -1, h, v) + self.b[None, :, None, None]

    def back(self, d):
        """The gradient of the input, from that of the output; those of the weights are kept."""
        n, _, h, v = d.shape
        g, k, p = self.groups, self.k, self.pad
        e = d.reshape(n, g, -1, h, v)
        K = self.W.reshape(g, -1, self.W.shape[1], k, k)
        self.dW = np.einsum("ngchwij,ngohw->gocij", self.w, e, optimize=True).reshape(self.W.shape)
        self.db = d.sum((0, 2, 3))
        out = np.zeros_like(self.x).reshape(n, g, -1, *self.x.shape[2:])
        for i in range(k):
            for j in range(k):
                out[:, :, :, i:i + h, j:j + v] += np.einsum("ngohw,goc->ngchw", e, K[..., i, j],
                                                            optimize=True)
        out = out.reshape(self.x.shape)
        return out[:, :, p:out.shape[2] - p, p:out.shape[3] - p]


class Net:
    """The network and its gradient."""

    def __init__(self, rng):
        c = CHANNELS
        self.first, self.depth = Conv(1, c, 3, 1, 1, rng), Conv(c, c, 3, 1, c, rng)
        self.point, self.deep = Conv(c, c, 1, 0, 1, rng), Conv(c, DEEP, 3, 0, 1, rng)
        self.dense = Conv(DEEP, CLASSES, 2, 0, 1, rng, 0.3)
        self.layers = [self.first, self.depth, self.point, self.deep, self.dense]

    def __call__(self, x):
        a = self.first(x)
        b = self.depth(np.clip(a, 0, 6))
        s = self.point(np.clip(b, 0, 6)) + np.clip(a, 0, 6)
        n, c, h, w = s.shape
        pooled = np.maximum(s, 0).reshape(n, c, h // 2, 2, w // 2, 2).mean((3, 5))
        d = self.deep(pooled)
        self.seen = a, b, s, d
        return self.dense(np.maximum(d, 0))[:, :, 0, 0]

    def back(self, x, y):
        """The gradient of the cross entropy with respect to the input."""
        o = self(x)
        p = np.exp(o - o.max(1, keepdims=True))
        p /= p.sum(1, keepdims=True)
        p[np.arange(len(y)), y] -= 1
        a, b, s, d = self.seen
        g = self.deep.back(self.dense.back(p[:, :, None, None] / len(y)) * (d > 0))
        g = np.repeat(np.repeat(g, 2, 2), 2, 3) / 4 * (s > 0)
        e = self.depth.back(self.point.back(g) * ((b > 0) & (b < 6)))
        return self.first.back((e + g) * ((a > 0) & (a < 6)))


def misled(net, x, y, eps, rng):
    """Images within ``eps`` of ``x``, moved up the gradient of the error."""
    z = x + rng.uniform(-eps, eps, x.shape)
    for _ in range(MOVES):
        z = z + 2 * eps / MOVES * np.sign(net.back(np.clip(z, 0, 1), y))
        z = np.clip(np.clip(z, x - eps, x + eps), 0, 1)
    return z


def train():
    rng = np.random.default_rng(SEED)
    net = Net(rng)
    params = [(layer, name) for layer in net.layers for name in ("W", "b")]
    m = [np.zeros_like(getattr(layer, name)) for layer, name in params]
    v = [np.zeros_like(a) for a in m]
    for t in range(1, STEPS + 1):
        x, y = images(BATCH, rng)
        net.back(misled(net, x, y, CHANGE * min(1.0, 2 * t / STEPS), rng), y)
        for i, (layer, name) in enumerate(params):       # Adam
            g = getattr(layer, "d" + name)
            m[i], v[i] = 0.9 * m[i] + 0.1 * g, 0.999 * v[i] + 0.001 * g * g
            step = m[i] / (1 - 0.9 ** t) / (np.sqrt(v[i] / (1 - 0.999 ** t)) + 1e-8)
            getattr(layer, name)[...] -= RATE * (1 if t < 0.7 * STEPS else 0.2) * step
    x, y = images(2000, np.random.default_rng(SEED + 1))
    print(f"right on {(net(x).argmax(1) == y).mean():.1%} of 2000 new images")
    return net


def main():
    net = train()
    r = lambda a: np.round(a, 4).tolist()                                    # noqa: E731
    shape = {"channels": CHANNELS, "height": SIZE, "width": SIZE}
    nodes = [
        {"op": "conv2d", **shape, "channels": 1, "padding": [1, 1, 1, 1], "activation": "relu6",
         "kernel": r(net.first.W), "bias": r(net.first.b)},
        {"op": "conv2d", **shape, "groups": CHANNELS, "padding": [1, 1, 1, 1],
         "activation": "relu6", "kernel": r(net.depth.W), "bias": r(net.depth.b)},
        {"op": "conv2d", **shape, "kernel": r(net.point.W), "bias": r(net.point.b)},
        {"op": "add", "inputs": [1, 3], "activation": "relu"},
        {"op": "avgpool2d", **shape, "size": [2, 2], "stride": [2, 2]},
        {"op": "conv2d", "channels": CHANNELS, "height": SIZE // 2, "width": SIZE // 2,
         "activation": "relu", "kernel": r(net.deep.W), "bias": r(net.deep.b)},
        {"op": "dense", "weights": r(net.dense.W.reshape(CLASSES, -1)), "bias": r(net.dense.b)}]
    out = Path(__file__).with_name("digits_cnn.json")
    out.write_text(json.dumps({"about": "Trained by make_digits_cnn.py on invented images.",
                               "nodes": nodes}) + "\n")
    print(f"wrote {out.name}")


if __name__ == "__main__":
    main()
