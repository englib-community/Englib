#!/usr/bin/env python3
"""Robustness of a small convolutional network with a residual connection. All data are
invented.

The network reads a 6 × 6 image (one channel, pixels in [0, 1]):
- a 3 × 3 convolution to 2 channels, with zero padding 1;
- a batch normalisation (folded at inference: a scale and a shift per channel) and a ReLU;
- a residual block: another 3 × 3 convolution, added to its input, then a ReLU;
- a 2 × 2 max pooling;
- a dense layer to two class scores;
- the margin, score 0 minus score 1, as one more dense node.
Its weights are random, of a fixed seed, as in a network before training.

The image is a bright 2 × 2 square. The certificate bounds the margin over every image within
EPS of it in each pixel (a perturbation bounded in the max norm): the margin stays above 0, so
no such image changes the class.

Results:
- accepted: the margin stays within the propagated bounds, above 0, for every image within
  EPS = 1/100 of the nominal one;
- refused: the claim "margin above 0" for EPS = 1/10, where interval propagation cannot show it
  (the claim may be true or false: the checker says only that this proof does not show it);
- refused: a tighter claim than propagation gives.
The network is also run in Python at random images of the box: a test of the producer, not a
proof; the certificate is the proof.

Usage:
    python3 residual_cnn.py            # build, check, print a summary
    python3 residual_cnn.py --write    # also refresh examples/certificates/

Question: Can a small change of an image change the class a network gives it?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import random
import sys
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, graph_bounds, graph_eval, net_graph_bounds_certificate

#: The image side, in pixels.
SIDE = 6
#: The channels after the first convolution.
CH = 2
#: The perturbation shown robust, and one too large for this proof.
EPS = Fraction(1, 100)
EPS_BIG = Fraction(1, 10)


def weights(seed=3):
    """Random weights in multiples of 1/64, the margin made positive at the nominal image."""
    rng = random.Random(seed)

    def w(scale=1):
        return Fraction(rng.randint(-64, 64), 64 * scale)

    conv1 = [[[[w(3) for _ in range(3)] for _ in range(3)]] for _ in range(CH)]
    conv2 = [[[[w(6) for _ in range(3)] for _ in range(3)] for _ in range(CH)]
             for _ in range(CH)]
    pooled = CH * (SIDE // 2) ** 2
    dense = [[w(4) for _ in range(pooled)] for _ in range(2)]
    nodes = [
        {"op": "conv2d", "channels": 1, "height": SIDE, "width": SIDE, "kernel": conv1,
         "bias": [w(8) for _ in range(CH)], "padding": [1, 1]},
        {"op": "scale", "channels": CH, "scale": [Fraction(5, 4), Fraction(3, 4)],
         "shift": [Fraction(-1, 16), Fraction(1, 32)]},
        {"op": "relu"},
        {"op": "conv2d", "channels": CH, "height": SIDE, "width": SIDE, "kernel": conv2,
         "bias": [w(8) for _ in range(CH)], "padding": [1, 1]},
        {"op": "add", "inputs": [3, 4]},
        {"op": "relu"},
        {"op": "maxpool2d", "channels": CH, "height": SIDE, "width": SIDE, "size": [2, 2]},
        {"op": "dense", "weights": dense, "bias": [0, 0]},
        {"op": "dense", "weights": [[1, -1]], "bias": [0]},
    ]
    return nodes


def image():
    """A dark image with a bright 2 × 2 square."""
    return [Fraction(1) if 2 <= r < 4 and 2 <= c < 4 else Fraction(0)
            for r in range(SIDE) for c in range(SIDE)]


NODES = weights()
X0 = image()
if graph_eval(NODES, X0)[0] < 0:  # the class of the nominal image is 0: margin above 0
    NODES[-1]["weights"] = [[-1, 1]]


def box(eps):
    return ([max(Fraction(0), a - eps) for a in X0], [min(Fraction(1), a + eps) for a in X0])


def cert(eps, low=None, high=None):
    lo, hi = box(eps)
    return net_graph_bounds_certificate(nodes=NODES, input_low=lo, input_high=hi,
                                        output_low=low, output_high=high,
                                        name=f"residual CNN, perturbation {eps}")


LO, HI = graph_bounds(NODES, *box(EPS))
GOOD = {"net_graph_bounds_residual_cnn": cert(EPS, [0])}
BAD = {"net_graph_bounds_residual_cnn_eps": cert(EPS_BIG, [0], [10]),
       "net_graph_bounds_residual_cnn_tight": cert(EPS, [LO[0] + Fraction(1, 1000)], HI)}


def main() -> int:
    m0 = graph_eval(NODES, X0)[0]
    big_lo, _ = graph_bounds(NODES, *box(EPS_BIG))
    print(f"margin at the image: {float(m0):.4f}")
    print(f"proved margin for EPS = {EPS}: {float(LO[0]):.4f} to {float(HI[0]):.4f}")
    print(f"interval lower bound for EPS = {EPS_BIG}: {float(big_lo[0]):.4f}")
    rng = random.Random(1)
    lo, hi = box(EPS)
    runs = [graph_eval(NODES, [a + (b - a) * Fraction(rng.randint(0, 100), 100)
                               for a, b in zip(lo, hi)])[0] for _ in range(200)]
    print(f"200 random images: margin {float(min(runs)):.4f} to {float(max(runs)):.4f}")
    ok_all = LO[0] > 0 and big_lo[0] < 0 and all(LO[0] <= r <= HI[0] for r in runs)
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:50s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:120]}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
