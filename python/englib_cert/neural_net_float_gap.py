"""Producer of ``relu-float-gap`` certificates: a bound on the distance between a feed-forward
ReLU network run in floating point and the same network in exact arithmetic, at the same input,
for every input of a box.

The network, the formats (``fmt``, ``products``, ``output``, ``subnormals``), the input box and
the splits are those of ``relu-float-bounds`` (``relu_float_bounds_certificate``). The gaps are
computed exactly as the checker computes them (``Englib.NeuralNet.gapsT``): layer by layer, the
exact interval ``[l, u]`` of each value, a bound ``e`` on the distance of the value as run, and a
box ``[fl, fh]`` of the values as run. The values as run lie in ``[l - e, u + e]`` cut by
``[fl, fh]`` (``clampLo``, ``clampHi``); over that box a row's rounding error ``E`` is bounded
with the larger of the totals of its positive and of its negative terms (``rowErrT``), its gap
is ``E + sum |w_i| e_i`` rounded up, and its value as run lies within ``E`` of its range over
that box and within the gap of its exact range. After ReLU a gap ``d`` of a row whose exact value
is at most ``h`` and whose value as run is at most ``f`` becomes
``min(d, max(0, h + d), max(0, h, f))``.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from ._common import _rat
from .neural_net import (Layers, _cells, _down, _exact, _fmt, _layers, _up,
                         relu_float_bounds_certificate)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["relu_float_gap", "relu_float_gap_certificate"]


def _row_err(row, bi, lo, hi, fmt, prod, out):
    """``rowErrT`` over the box ``[lo, hi]``, or ``None`` when ``rowOkT`` fails."""
    u, eta, big = fmt
    n = min(len(row), len(lo))
    zero = Fraction(0)
    A = sum((max(abs(w * a), abs(w * h)) for w, a, h in zip(row, lo, hi)), zero) + abs(bi)
    pos = sum((max(zero, w * a, w * h) for w, a, h in zip(row, lo, hi)), zero)
    neg = sum((max(zero, -(w * a), -(w * h)) for w, a, h in zip(row, lo, hi)), zero)
    M = max(pos + max(zero, bi), neg + max(zero, -bi))
    if not n * u < 1:
        return None
    pu, pe, pbig = fmt if prod == "same" else (prod or (0, 0, A))
    P = _up(1 / (1 - n * u))
    M1 = M + pu * A + n * pe
    if A > pbig or P * (M1 + n * eta) > big:
        return None
    err = (P - 1) * M1 + n * P * eta + pu * A + n * pe
    if out is not None:
        ou, oe, obig = out
        if M + err > obig:
            return None
        err = err + ou * (M + err) + oe
    return err


def _dot_lo(row, lo, hi):
    """``dotLo``: the least value of ``row . x`` over the box."""
    return sum((w * (a if w >= 0 else h) for w, a, h in zip(row, lo, hi)), Fraction(0))


def _dot_hi(row, lo, hi):
    """``dotHi``: the greatest value of ``row . x`` over the box."""
    return sum((w * (h if w >= 0 else a) for w, a, h in zip(row, lo, hi)), Fraction(0))


def _gaps(net, lo, hi, fmt, prod="same", out=None):
    """The gaps of the outputs on the cell ``[lo, hi]`` (``gapsT``), or ``None`` if a row may
    overflow."""
    zero = Fraction(0)
    e = [zero] * len(lo)
    flo, fhi = list(lo), list(hi)
    g: list[Fraction] = e
    for i, (W, b) in enumerate(net):
        blo = [min(max(a - d, f), h + d) for a, h, d, f in zip(lo, hi, e, flo)]
        bhi = [max(min(h + d, f), a - d) for a, h, d, f in zip(lo, hi, e, fhi)]
        g, alo, ahi, nlo, nhi = [], [], [], [], []
        for row, bi in zip(W, b):
            err = _row_err(row, bi, blo, bhi, fmt, prod, out)
            if err is None:
                return None
            gi = _up(err + sum((abs(w) * d for w, d in zip(row, e)), zero))
            al = _dot_lo(row, lo, hi) + bi
            ah = _dot_hi(row, lo, hi) + bi
            g.append(gi)
            alo.append(al)
            ahi.append(ah)
            nlo.append(max(_down(_dot_lo(row, blo, bhi) + bi - err), al - gi))
            nhi.append(min(_up(_dot_hi(row, blo, bhi) + bi + err), ah + gi))
        if i < len(net) - 1:
            e = [min(d, max(zero, h + d), max(zero, h, f)) for h, f, d in zip(ahi, nhi, g)]
            lo = [max(zero, a) for a in alo]
            hi = [max(zero, a) for a in ahi]
            flo = [max(zero, a) for a in nlo]
            fhi = [max(zero, a) for a in nhi]
    return g


def relu_float_gap(layers: Layers, input_low: Sequence, input_high: Sequence,
                   splits: Sequence[int] | None = None, fmt: str = "binary32",
                   products: str | None = None, output: str | None = None,
                   subnormals: str = "keep") -> list[Fraction]:
    """The gaps the ``relu-float-gap`` checker computes: for each output, the greatest over the
    cells of the split box of the propagated bound on ``|y_float - y_exact|`` at the same input,
    for the network run in ``fmt`` (``"binary16"``, ``"binary32"``, ``"binary64"``,
    ``"bfloat16"``, ``"e5m2"`` or ``"e4m3"``; mixed precision with ``products`` and ``output``
    as in ``relu_float_bounds``). Raises ``ValueError`` if a value may overflow."""
    if subnormals not in ("keep", "flush"):
        raise ValueError(f"subnormals {subnormals!r}: use keep or flush")
    fl = subnormals == "flush"
    F = _fmt(fmt, fl)
    prod = "same" if products is None else (None if products == "exact" else
                                            _fmt(products, fl))
    out = None if output is None else _fmt(output, fl)
    net = _layers(layers)
    lo = [_exact(a) for a in input_low]
    hi = [_exact(a) for a in input_high]
    ks = list(splits) if splits is not None else [1] * len(lo)
    best: list[Fraction] | None = None
    for cl, cu in _cells(lo, hi, ks):
        g = _gaps(net, cl, cu, F, prod, out)
        if g is None:
            raise ValueError(f"on the cell from {cl} to {cu}, a value may overflow {fmt}")
        best = g if best is None else [max(p, q) for p, q in zip(best, g)]
    assert best is not None
    return best


def relu_float_gap_certificate(*, layers: Layers, input_low: Sequence, input_high: Sequence,
                               fmt: str = "binary32", gap: Sequence | None = None,
                               splits: Sequence[int] | None = None,
                               training: Sequence[Sequence] | None = None,
                               name: str | None = None, products: str | None = None,
                               output: str | None = None, subnormals: str = "keep") -> dict:
    """A ``relu-float-gap`` certificate: for every input of the box, the network run in ``fmt``
    (sums in any order; mixed precision and ``subnormals`` as in ``relu_float_gap``) stays
    within ``gap[k]`` of the exact network at the same input, output by output. Without a
    claimed gap, that of ``relu_float_gap`` is claimed."""
    if gap is None:
        gap = relu_float_gap(layers, input_low, input_high, splits, fmt, products, output,
                             subnormals)
    base = relu_float_bounds_certificate(layers=layers, input_low=input_low,
                                         input_high=input_high, fmt=fmt,
                                         output_low=[0] * len(gap), output_high=[0] * len(gap),
                                         splits=splits, training=training, name=name,
                                         products=products, output=output,
                                         subnormals=subnormals)
    cert = {k: v for k, v in base.items() if k not in ("outputLow", "outputHigh")}
    cert["kind"] = "relu-float-gap"
    cert["gap"] = [_rat(_exact(x)) for x in gap]
    return cert
