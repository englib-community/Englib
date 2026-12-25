"""Producer of ``relu-equivalence`` certificates: a bound on the distance between the outputs of
two feed-forward ReLU networks of the same shape, both in exact arithmetic, at the same input,
for every input of a box.

Typical pairs: a network and its pruned copy (``prune_layers``), its copy with weights rounded
to a number of decimal digits or to a binary format (``round_layers``), or a network with a
batch normalisation after its dense layers and the same network with the normalisations fused
into the dense layers (``fuse_layers``; the fusion is exact, so the gap is 0).

A layer of the first network is ``(W, b)``, ``(W, b, scale)`` or ``(W, b, scale, shift)``:
``scale * (W x + b) + shift`` per output (``None`` for no scaling or no shift), then ReLU except
after the last layer. The layers of the second network are ``(W, b)``. Numbers given as floats
are taken exactly, as in ``englib_cert.neural_net``.

The gaps are computed exactly as the checker computes them (``Englib.NeuralNet.gapsE``): layer
by layer, the box ``[l1, u1]`` of the values of the first network (fused), the box ``[l2, u2]``
of those of the second, and a bound ``e`` on their distance. For rows ``w1, b1`` and ``w2, b2``,
with ``d = w2 - w1`` and ``c = b2 - b1``, the bound is the smaller of
``max(hi, -lo) + sum |w2_i| e_i`` (``[lo, hi]`` the range of ``d . x + c`` over ``[l1, u1]``)
and the same with the range over ``[l2, u2]`` and ``sum |w1_i| e_i``. After ReLU a bound ``g``
of a row at most ``h1`` in the first network and ``h2`` in the second becomes
``min(g, max(0, h1 + g), max(0, h1, h2))``.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from ._common import _rat
from .neural_net import FORMATS, Layers, _cells, _exact, _layers

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["batch_norm_affine", "fuse_layers", "prune_layers", "relu_equivalence",
           "relu_equivalence_certificate", "relu_post_eval", "round_layers"]

PostLayers = Sequence[Sequence]


def _post(layers: PostLayers):
    """The layers of the first network as exact ``(W, b, scale or None, shift or None)``."""
    out = []
    for L in layers:
        W, b = L[0], L[1]
        scale = L[2] if len(L) > 2 else None
        shift = L[3] if len(L) > 3 else None
        n = len(W)
        if len(b) != n or (scale is not None and len(scale) != n) or (
                shift is not None and len(shift) != n):
            raise ValueError("bias, scale and shift need one entry per row of the weights")
        out.append(([[_exact(w) for w in row] for row in W], [_exact(v) for v in b],
                    None if scale is None else [_exact(v) for v in scale],
                    None if shift is None else [_exact(v) for v in shift]))
    return out


def batch_norm_affine(gamma: Sequence, beta: Sequence, mean: Sequence, std: Sequence
                      ) -> tuple[list[Fraction], list[Fraction]]:
    """The affine map per output of a batch normalisation at inference,
    ``gamma * (z - mean) / std + beta``, as ``(scale, shift)`` with ``scale = gamma / std`` and
    ``shift = beta - scale * mean``, in exact fractions. ``std`` is the number the runtime
    divides by (``sqrt(var + eps)`` as computed, taken exactly): the square root itself is not
    checked."""
    scale = [_exact(g) / _exact(s) for g, s in zip(gamma, std)]
    shift = [_exact(b) - k * _exact(m) for b, k, m in zip(beta, scale, mean)]
    return scale, shift


def fuse_layers(layers: PostLayers) -> list[tuple[list[list[Fraction]], list[Fraction]]]:
    """The dense layers that compute the same maps (``PLayer.fuse``): row ``i`` of the weights
    times ``scale[i]``, and the bias ``scale[i] * b[i] + shift[i]``, exactly."""
    out = []
    for W, b, scale, shift in _post(layers):
        if scale is not None:
            W = [[s * w for w in row] for s, row in zip(scale, W)]
            b = [s * v for s, v in zip(scale, b)]
        if shift is not None:
            b = [v + t for v, t in zip(b, shift)]
        out.append((W, b))
    return out


def relu_post_eval(layers: PostLayers, x: Sequence) -> list[Fraction]:
    """The output of the first network at ``x`` in exact arithmetic, each affine map per output
    applied after its dense map (``evalP``), without fusing."""
    v = [_exact(a) for a in x]
    net = _post(layers)
    zero = Fraction(0)
    for i, (W, b, scale, shift) in enumerate(net):
        v = [sum((w * a for w, a in zip(row, v)), zero) + bi for row, bi in zip(W, b)]
        if scale is not None:
            v = [s * a for s, a in zip(scale, v)]
        if shift is not None:
            v = [a + t for a, t in zip(v, shift)]
        if i < len(net) - 1:
            v = [max(zero, a) for a in v]
    return v


def prune_layers(layers: Layers, threshold) -> list[tuple[list[list[Fraction]], list[Fraction]]]:
    """The network with every weight below ``threshold`` in magnitude set to 0 (magnitude
    pruning; the biases are kept, and so is the shape)."""
    t = _exact(threshold)
    return [([[w if abs(w) >= t else Fraction(0) for w in row] for row in W], b)
            for W, b in _layers(layers)]


def _round_binary(x: Fraction, fmt: str) -> Fraction:
    """``x`` rounded to nearest, ties to even, in a binary format of ``FORMATS`` (precision
    ``p``, greatest exponent ``emax``, least exponent ``1 - emax``, subnormal numbers kept)."""
    p, emax = FORMATS[fmt]
    if x == 0:
        return x
    n, d = abs(x.numerator), x.denominator
    e = n.bit_length() - d.bit_length()
    if Fraction(n, d) < Fraction(2) ** e:
        e -= 1
    q = Fraction(2) ** max(e - (p - 1), 1 - emax - (p - 1))
    r = round(x / q) * q
    if abs(r) > (2 - Fraction(2) ** (1 - p)) * Fraction(2) ** emax:
        raise ValueError(f"{float(x)} overflows {fmt}")
    return r


def round_layers(layers: Layers, digits: int | None = None, fmt: str | None = None
                 ) -> list[tuple[list[list[Fraction]], list[Fraction]]]:
    """The network with every weight and bias rounded to nearest (ties to even): to ``digits``
    decimal digits after the point, or to the binary format ``fmt`` (``"binary16"``,
    ``"binary32"``, ``"binary64"``, ``"bfloat16"``). Give one of the two."""
    if (digits is None) == (fmt is None):
        raise ValueError("give digits or fmt, not both")
    if fmt is not None and fmt not in ("binary16", "binary32", "binary64", "bfloat16"):
        raise ValueError(f"format {fmt!r}: use binary16, binary32, binary64 or bfloat16")

    def rnd(v: Fraction) -> Fraction:
        if fmt is not None:
            return _round_binary(v, fmt)
        return Fraction(round(v * 10 ** digits), 10 ** digits)

    return [([[rnd(w) for w in row] for row in W], [rnd(v) for v in b])
            for W, b in _layers(layers)]


def _range(d, c, lo, hi):
    """``max(hi, -lo)`` for the range ``[lo, hi]`` of ``d . x + c`` over the box."""
    zero = Fraction(0)
    low = sum((w * (a if w >= 0 else h) for w, a, h in zip(d, lo, hi)), zero) + c
    high = sum((w * (h if w >= 0 else a) for w, a, h in zip(d, lo, hi)), zero) + c
    return max(high, -low)


def _aff(W, b, lo, hi):
    """``affLo`` and ``affHi``: the ranges of the rows over the box."""
    zero = Fraction(0)
    return ([sum((w * (a if w >= 0 else h) for w, a, h in zip(row, lo, hi)), zero) + bi
             for row, bi in zip(W, b)],
            [sum((w * (h if w >= 0 else a) for w, a, h in zip(row, lo, hi)), zero) + bi
             for row, bi in zip(W, b)])


def _gaps(net1, net2, lo, hi):
    """The bounds on the difference of the outputs on the cell ``[lo, hi]`` (``gapsE``)."""
    zero = Fraction(0)
    e = [zero] * len(lo)
    l1, u1, l2, u2 = list(lo), list(hi), list(lo), list(hi)
    g: list[Fraction] = e
    for i, ((W1, b1), (W2, b2)) in enumerate(zip(net1, net2)):
        g = []
        for w1, c1, w2, c2 in zip(W1, b1, W2, b2):
            d = [p - q for p, q in zip(w2, w1)]
            c = c2 - c1
            g.append(min(_range(d, c, l1, u1) + sum((abs(w) * v for w, v in zip(w2, e)), zero),
                         _range(d, c, l2, u2) + sum((abs(w) * v for w, v in zip(w1, e)), zero)))
        if i < len(net1) - 1:
            a1, h1 = _aff(W1, b1, l1, u1)
            a2, h2 = _aff(W2, b2, l2, u2)
            e = [min(v, max(zero, p + v), max(zero, p, q)) for p, q, v in zip(h1, h2, g)]
            l1, u1 = [max(zero, a) for a in a1], [max(zero, a) for a in h1]
            l2, u2 = [max(zero, a) for a in a2], [max(zero, a) for a in h2]
    return g


def _same_shape(net1, net2) -> bool:
    return len(net1) == len(net2) and all(
        len(W1) == len(W2) == len(b1) == len(b2) and all(
            len(p) == len(q) for p, q in zip(W1, W2))
        for (W1, b1), (W2, b2) in zip(net1, net2))


def relu_equivalence(layers: PostLayers, layers2: Layers, input_low: Sequence,
                     input_high: Sequence, splits: Sequence[int] | None = None
                     ) -> list[Fraction]:
    """The gaps the ``relu-equivalence`` checker computes: for each output, the greatest over
    the cells of the split box of the propagated bound on ``|y2 - y1|`` at the same input
    (``y1``: the first network, with its affine maps per output; ``y2``: the second). Raises
    ``ValueError`` if the two networks do not have the same shape."""
    net1 = fuse_layers(layers)
    net2 = _layers(layers2)
    if not _same_shape(net1, net2):
        raise ValueError("the two networks must have the same shape (pad the smaller with zero "
                         "rows and columns)")
    lo = [_exact(a) for a in input_low]
    hi = [_exact(a) for a in input_high]
    ks = list(splits) if splits is not None else [1] * len(lo)
    best: list[Fraction] | None = None
    for cl, cu in _cells(lo, hi, ks):
        g = _gaps(net1, net2, cl, cu)
        best = g if best is None else [max(p, q) for p, q in zip(best, g)]
    assert best is not None
    return best


def relu_equivalence_certificate(*, layers: PostLayers, layers2: Layers, input_low: Sequence,
                                 input_high: Sequence, gap: Sequence | None = None,
                                 splits: Sequence[int] | None = None,
                                 training: Sequence[Sequence] | None = None,
                                 name: str | None = None) -> dict:
    """A ``relu-equivalence`` certificate: for every input of the box, the second network stays
    within ``gap[k]`` of the first at the same input, output by output, both in exact
    arithmetic. Without a claimed gap, that of ``relu_equivalence`` is claimed."""
    if gap is None:
        gap = relu_equivalence(layers, layers2, input_low, input_high, splits)
    first = []
    for W, b, scale, shift in _post(layers):
        L: dict = {"weights": [[_rat(w) for w in row] for row in W],
                   "bias": [_rat(v) for v in b]}
        if scale is not None:
            L["scale"] = [_rat(v) for v in scale]
        if shift is not None:
            L["shift"] = [_rat(v) for v in shift]
        first.append(L)
    cert: dict = {"kind": "relu-equivalence", "layers": first,
                  "layers2": [{"weights": [[_rat(w) for w in row] for row in W],
                               "bias": [_rat(v) for v in b]} for W, b in _layers(layers2)],
                  "inputLow": [_rat(_exact(a)) for a in input_low],
                  "inputHigh": [_rat(_exact(a)) for a in input_high]}
    if splits is not None:
        cert["splits"] = [int(k) for k in splits]
    cert["gap"] = [_rat(_exact(x)) for x in gap]
    if training is not None:
        cert["training"] = [[_rat(_exact(a)) for a in t] for t in training]
    if name is not None:
        cert["name"] = name
    return cert
