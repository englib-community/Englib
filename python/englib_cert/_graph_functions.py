"""The operations of network graphs beyond layers and activations: products, squares, exponentials,
reciprocals, sines and cosines, and the softmax of rows, for the producers of the ``net-graph``
kinds. The checker computes every bound again.
"""

from __future__ import annotations

import math
from fractions import Fraction

#: The names this module exports: none, it serves the producers of the ``net-graph`` kinds.
__all__ = []

#: The functions of one variable among these operations, by their names in a certificate.
FUNCTIONS = {"square": "square", "exp": "exp", "reciprocal": "recip", "sin": "sin", "cos": "cos"}

#: The cells of ``TrigLine`` in the checker.
CELLS = 8


def _trig_low(sine: bool, sign: int, l: Fraction, u: Fraction) -> Fraction:
    """About ``TrigLine.low``, a little below it: a lower bound of ``sign`` times the sine or the
    cosine over ``[l, u]``."""
    h = (u - l) / (2 * CELLS)
    out = None
    for k in range(CELLS):
        t = l + (2 * k + 1) * h
        z = float(t)
        e = Fraction(4e-15 * (1 + abs(z)))          # above the error of the functions of `math`
        v, d = (math.sin(z), math.cos(z)) if sine else (math.cos(z), -math.sin(z))
        low = Fraction(sign * v) - e - (abs(Fraction(d)) + e) * h - h * h / 2
        out = low if out is None else min(out, low)
    return max(Fraction(-1), out)


def bounds(kind, l, u, exp_dn, exp_up):
    """The bounds of a function of one variable over ``[l, u]`` (``GOp.box``), those of the sine and
    cosine a little wider."""
    if kind == "square":
        return (l * l if l >= 0 else u * u if u <= 0 else Fraction(0)), max(l * l, u * u)
    if kind == "exp":
        return exp_dn(l), exp_up(u)
    if kind == "recip":
        if l <= 0 <= u:
            raise ValueError(f"the reciprocal of a number in [{float(l)}, {float(u)}], "
                             "which holds 0")
        return 1 / u, 1 / l
    return _trig_low(kind == "sin", 1, l, u), -_trig_low(kind == "sin", -1, l, u)


def value(kind, x):
    """The value of a function of one variable at a fraction: exact for the square and the
    reciprocal, in floating point for the others."""
    if kind == "square":
        return x * x
    if kind == "recip":
        return 1 / x
    return Fraction({"exp": math.exp, "sin": math.sin, "cos": math.cos}[kind](float(x)))


def lines(np, kind, l, u, flat=False):
    """The lines of the checker around a function over ``[l, u]``: slopes and constants, below and
    above (``SmoothLine.expLines`` and the others, without their rounding). ``flat``: only the slope
    0 for the sine and cosine, which gives their range."""
    if kind == "exp":
        t = (l + u) / 2
        p, a, b = np.exp(t), np.exp(l), np.exp(u)
        s = np.where(u > l, (b - a) / np.maximum(u - l, 1e-300), 0.0)
        return p, p * (1 - t), s, np.maximum(a - s * l, b - s * u)
    if kind == "recip":
        neg = u < 0
        l, u = np.where(neg, -u, l), np.where(neg, -l, u)
        t = (l + u) / 2
        a, b, c, d = -1 / t ** 2, 2 / t, -1 / (l * u), 1 / l + 1 / u
        return (np.where(neg, c, a), np.where(neg, -d, b), np.where(neg, a, c),
                np.where(neg, -b, d))
    f, g = (np.sin, np.cos) if kind == "sin" else (np.cos, lambda z: -np.sin(z))
    h = ((u - l) / (2 * CELLS))[..., None]
    t = l[..., None] + (2 * np.arange(CELLS) + 1) * h
    out = []
    for sign in (1, -1):
        v, d = sign * f(t), sign * g(t)
        run = t[..., -1:] - t[..., :1]
        chord = np.where(run > 0, (v[..., -1:] - v[..., :1]) / np.maximum(run, 1e-300), 0.0)
        s = 0 * chord if flat else np.concatenate([chord, d], -1)
        k = (v[..., None, :] - s[..., None] * t[..., None, :]
             - np.abs(d[..., None, :] - s[..., None]) * h[..., None]
             - h[..., None] ** 2 / 2).min(-1)
        high, gap = s * ((l + u) / 2)[..., None] + k, h ** 2 / 2
        at = np.zeros(high.shape[:-1] + (1,), int)
        for i in range(1, high.shape[-1]):          # the choice of ``SmoothLine.trigBelow``
            at = np.where(np.take_along_axis(high, at, -1) + gap < high[..., i:i + 1], i, at)
        out += [sign * np.take_along_axis(s, at, -1)[..., 0],
                sign * np.take_along_axis(k, at, -1)[..., 0]]
    return tuple(out)


def planes(np, n, l, u, low, up):
    """The planes of ``SoftmaxLine`` around each entry of the softmax of rows of ``n`` entries over
    ``[l, u]``, its output in ``[low, up]``: the coefficients of the entries of its row and a
    constant, below and above. The last axis of the coefficients is the row's."""
    l, u, low, up = np.broadcast_arrays(l, u, np.maximum(low, 0), up)
    shape = l.shape[:-1] + (-1, n)
    l, u, low, up = (v.reshape(shape) for v in (l, u, low, up))
    m = (l + u) / 2
    a, b, t = (p[..., None, :] - q[..., :, None] for p, q in ((l, u), (u, l), (m, m)))
    ea, eb, et = np.exp(a), np.exp(b), np.exp(t)
    eye = np.eye(n, dtype=bool)
    s = np.where(b > a, (eb - ea) / np.maximum(b - a, 1e-300), 0.0)
    out = []
    for slope, const, below in ((s, np.maximum(ea - s * a, eb - s * b), True),
                                (et, et * (1 - t), False)):
        slope, const = np.where(eye, 0.0, slope), np.where(eye, 1.0, const)
        K = const.sum(-1)
        if below:
            q = 1 / ((slope * t).sum(-1) + K)
            c, f = 2 * q, q * q
        else:
            c, f = low + up, low * up
        coef = -f[..., None] * slope
        coef = coef + eye * (f * slope.sum(-1))[..., None]
        out += [coef, c - f * K]
    return tuple(out)


def softmax_error(np, n, l, u, c, acc, out):
    """``SoftmaxError.total`` for each row of ``n`` entries of a softmax as run, its input in
    ``[l, u]``: ``c`` is the accuracy of the exponential, ``acc`` and ``out`` the formats of the
    sums and of the outputs. A little above it, and infinite where its conditions fail."""
    r, eta, big = acc
    l, u = (v.reshape(v.shape[:-1] + (-1, n)) for v in np.broadcast_arrays(l, u))
    W = u.max(-1) - l.min(-1)
    d = r * W + eta
    rel = np.expm1(d) + c * r * np.exp(d)
    k = n - 1
    P = 1 / (1 - k * r) if k * r < 1 else np.inf
    a = rel + n * c * eta
    s = a + (P - 1) * (1 + a) + k * P * eta
    q = (rel + c * eta + s) / np.where(s < 1, 1 - s, 1)
    e = q + r * (1 + q) + eta
    if out is not None:
        e = e + out[0] * (1 + q + e) + out[1]
    good = (W <= big) & (s < 1) & (P * (n * (1 + rel + c * eta) + k * eta) <= big)
    e = np.where(good, e * (1 + 1e-9) + 1e-15, np.inf)
    return np.repeat(e, n, -1)


def mul_const(np, A, d, e, l, u, m, v):
    """``ProductLine.mulConst`` and the corner that gives it."""
    A, d, e, l, u, m, v = np.broadcast_arrays(A, d, e, l, u, m, v)
    x, y = np.stack([l, l, u, u]), np.stack([m, v, m, v])
    vals = A * x * y - d * x - e * y
    at = vals.argmin(0)[None]
    return tuple(np.take_along_axis(w, at, 0)[0] for w in (vals, x, y))


def square_const(np, A, d, l, u):
    """``ProductLine.squareConst`` and the point that gives it."""
    A, d, l, u = np.broadcast_arrays(A, d, l, u)
    flat = np.where(A > 1e-100, d / (2 * np.maximum(A, 1e-100)), l)
    pts = np.stack([l, u, np.clip(flat, l, u)])
    vals = A * pts ** 2 - d * pts
    at = vals.argmin(0)[None]
    return np.take_along_axis(vals, at, 0)[0], np.take_along_axis(pts, at, 0)[0]
