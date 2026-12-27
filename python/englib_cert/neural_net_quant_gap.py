"""Producer of ``quantized-net-gap`` certificates: a bound on the distance between a quantised
network run in integer arithmetic, its output dequantised, and its reference network (rational
weights, usually the float network before quantisation), at the same input, for every input of a
box.

The quantised layers are those of ``quantized-net-bounds`` (``quantize_layer``); each has the
scale of its output (``output_scales``). The input ``x`` is quantised as
``clamp(input_min, input_max, input_zero + R(x / input_scale))`` with the rounding ``R`` of the
network. The gaps are computed exactly as the checker computes them
(``Englib.NeuralNet.qgGaps``): layer by layer, the exact interval of each reference value and a
bound ``e`` on the distance of the dequantised value; a row's gap is the error of its dequantised
weights over the box, plus ``sum |w_hat_j| e_j``, plus the rounding (half a step to nearest, a
step for directed roundings) and the saturation of its clamp, each in the scale of the output;
after ReLU a gap ``g`` of a row whose reference value is at most ``h`` becomes
``min(g, max(0, h + g))``.

For a network graph with convolutions (``quantize_graph``), ``quantized_graph_gap_certificate``: its
gaps come from linear forms in the difference of the two networks, found in floating point and
rounded up; the checker computes them again.
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence

from ._common import _rat, fraction_text, read_fraction
from .neural_net import (QUANT_ROUNDINGS, Layers, _cells, _clamp, _exact, _expand, _layers, _lit,
                         _qlayer, _qround, _up, quantized_eval)
from .neural_net_int_graph import _expand as _expand_int

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["quantize_input", "dequantized_eval", "quantized_net_gap",
           "quantized_net_gap_certificate", "quantized_graph_gap",
           "quantized_graph_gap_certificate"]

_DIRECTED = ("floor", "ceil", "towardZero")


def _err(rounding: str) -> Fraction:
    """``QRound.err``: 1/2 to nearest, 1 for the directed roundings."""
    if rounding not in QUANT_ROUNDINGS:
        raise ValueError(f"rounding {rounding!r}: use one of {', '.join(QUANT_ROUNDINGS)}")
    return Fraction(1) if rounding in _DIRECTED else Fraction(1, 2)


def quantize_input(x: Sequence, input_scale, input_zero, input_min, input_max,
                   rounding: str) -> list[int]:
    """The quantised input ``clamp(input_min, input_max, input_zero + R(x_j / input_scale))``
    (``NeuralNet.quantIn``)."""
    s, z = _exact(input_scale), _exact(input_zero)
    lo, hi = _exact(input_min), _exact(input_max)
    return [int(_clamp(lo, hi, z + _qround(rounding, _exact(v) / s))) for v in x]


def dequantized_eval(layers: Sequence[dict], output_scale, x: Sequence, input_scale,
                     input_min, input_max, rounding: str,
                     input_zero=None) -> list[Fraction]:
    """The output of the quantised network at the input ``x``: ``x`` quantised, run in
    integer arithmetic (``quantized_eval``), dequantised as
    ``output_scale * (q - outputZero)``."""
    z = layers[0]["inputZero"] if input_zero is None else input_zero
    q = quantize_input(x, input_scale, z, input_min, input_max, rounding)
    zo = _exact(layers[-1]["outputZero"])
    return [_exact(output_scale) * (v - zo) for v in quantized_eval(layers, q, rounding)]


def _dot_lo(w, lo, hi):
    return sum((a * (p if a >= 0 else q) for a, p, q in zip(w, lo, hi)), Fraction(0))


def _dot_hi(w, lo, hi):
    return sum((a * (q if a >= 0 else p) for a, p, q in zip(w, lo, hi)), Fraction(0))


def _sat(lo, hi, wl, wu):
    """``satOut``: how far a value in ``[wl, wu]`` may lie outside ``[lo, hi]``."""
    return max(Fraction(0), max(lo - wl, wu - hi))


def _pre_gap(sx, sy, m, wq, bq, wr, br, lo, hi, e):
    """``preGap``: the gap of a row before rounding, in the units of the reference."""
    wh = [sy * m * v / sx for v in wq]
    c = sy * m * bq - br
    d = [a - b for a, b in zip(wh, wr)]
    return (max(abs(c + _dot_lo(d, lo, hi)), abs(c + _dot_hi(d, lo, hi)))
            + sum((abs(a) * b for a, b in zip(wh, e)), Fraction(0)))


def _gaps(qnet, scales, ref, lo, hi, s_in, z_in, in_min, in_max, err):
    """``qgGaps`` on one cell ``[lo, hi]``, from the input gaps ``inGap``."""
    e = [_up(s_in * (err + _sat(in_min, in_max, z_in + a / s_in, z_in + b / s_in)))
         for a, b in zip(lo, hi)]
    sx = s_in
    for i, (L, sy, (WR, BR)) in enumerate(zip(qnet, scales, ref)):
        last = i == len(qnet) - 1
        g, nlo, nhi = [], [], []
        for wq, bq, m, wr, br in zip(L["W"], L["b"], L["m"], WR, BR):
            D = _pre_gap(sx, sy, m, wq, bq, wr, br, lo, hi, e)
            zl, zh = _dot_lo(wr, lo, hi) + br, _dot_hi(wr, lo, hi) + br
            if last:
                g.append(_up(sy * err + D + sy * _sat(L["lo"], L["hi"], L["zy"] + zl / sy,
                                                      L["zy"] + zh / sy)))
            else:
                gi = err + D / sy + max(Fraction(0), L["zy"] + zh / sy - L["hi"])
                g.append(_up(sy * min(gi, max(Fraction(0), zh / sy + gi))))
            nlo.append(max(Fraction(0), zl))
            nhi.append(max(Fraction(0), zh))
        e, lo, hi, sx = g, nlo, nhi, sy
    return e


def _check_net(qnet, scales, ref, z_in, in_min, in_max, acc):
    """The conditions the checker tests apart from the gaps; raises ``ValueError``."""
    zp, rlo, rhi = z_in, in_min, in_max
    for i, (L, sy, (WR, BR)) in enumerate(zip(qnet, scales, ref)):
        if L["zx"] != zp:
            raise ValueError(f"layer {i}: inputZero {L['zx']}, but its input has zero point {zp}")
        if i < len(qnet) - 1 and L["lo"] != L["zy"]:
            raise ValueError(f"layer {i}: a hidden layer must clamp from its outputZero")
        if not sy > 0:
            raise ValueError(f"layer {i}: output scale must be greater than 0")
        if len(WR) != len(L["W"]) or any(len(a) != len(b) for a, b in zip(WR, L["W"])):
            raise ValueError(f"layer {i}: the reference layer has another shape")
        for row, b in zip(L["W"], L["b"]):
            r = abs(b) + sum((max(abs(w * (rlo - L["zx"])), abs(w * (rhi - L["zx"])))
                              for w in row), Fraction(0))
            if r > acc:
                raise ValueError(f"layer {i}: an accumulator may reach {r}, more than {acc}")
        zp, rlo, rhi = L["zy"], L["lo"], L["hi"]


def quantized_net_gap(layers: Sequence[dict], output_scales: Sequence, reference: Layers,
                      input_scale, input_min, input_max, input_low: Sequence,
                      input_high: Sequence, rounding: str, input_zero=None,
                      splits: Sequence[int] | None = None,
                      accumulator_bits: int = 32) -> list[Fraction]:
    """The gaps the ``quantized-net-gap`` checker computes: for each output, the greatest over
    the cells of the split box of the propagated bound on
    ``|output_scales[-1] * (q_y - outputZero) - y_reference|`` at the same input. Raises
    ``ValueError`` if a condition of the checker fails (zero points, fused ReLU, shapes,
    accumulators)."""
    err = _err(rounding)
    qnet = [_qlayer(L) for L in layers]
    scales = [_exact(s) for s in output_scales]
    ref = _layers(reference)
    s_in = _exact(input_scale)
    z_in = _exact(layers[0]["inputZero"] if input_zero is None else input_zero)
    in_min, in_max = _exact(input_min), _exact(input_max)
    if not s_in > 0 or in_min > in_max:
        raise ValueError("input_scale must be greater than 0 and input_min at most input_max")
    _check_net(qnet, scales, ref, z_in, in_min, in_max, 2 ** (accumulator_bits - 1) - 1)
    lo = [_exact(a) for a in input_low]
    hi = [_exact(a) for a in input_high]
    ks = list(splits) if splits is not None else [1] * len(lo)
    best: list[Fraction] | None = None
    for cl, cu in _cells(lo, hi, ks):
        g = _gaps(qnet, scales, ref, cl, cu, s_in, z_in, in_min, in_max, err)
        best = g if best is None else [max(p, q) for p, q in zip(best, g)]
    assert best is not None
    return best


def quantized_net_gap_certificate(*, layers: Sequence[dict], output_scales: Sequence,
                                  reference: Layers, input_scale, input_min, input_max,
                                  input_low: Sequence, input_high: Sequence, rounding: str,
                                  input_zero=None, splits: Sequence[int] | None = None,
                                  accumulator_bits: int | None = None,
                                  gap: Sequence | None = None, name: str | None = None) -> dict:
    """A ``quantized-net-gap`` certificate: for every input of the box, the quantised network
    (layers of ``quantize_layer``) run on the quantised input and dequantised stays within
    ``gap[k]`` of the reference network, output by output. Without a claimed gap, that of
    ``quantized_net_gap`` is claimed. Reference weights given as floats are taken exactly."""
    if gap is None:
        gap = quantized_net_gap(layers, output_scales, reference, input_scale, input_min,
                                input_max, input_low, input_high, rounding, input_zero,
                                splits, accumulator_bits or 32)
    cert: dict = {"kind": "quantized-net-gap", "rounding": rounding}
    if accumulator_bits is not None:
        cert["accumulatorBits"] = accumulator_bits
    cert["inputScale"] = fraction_text(_exact(input_scale))
    if input_zero is not None:
        cert["inputZero"] = fraction_text(_exact(input_zero))
    cert["inputMin"] = fraction_text(_exact(input_min))
    cert["inputMax"] = fraction_text(_exact(input_max))
    cert["layers"] = [{k: (v if isinstance(v, (list, str)) else fraction_text(v))
                       for k, v in L.items()} for L in layers]
    cert["outputScales"] = [fraction_text(_exact(s)) for s in output_scales]
    cert["reference"] = [{"weights": [[_rat(w) for w in row] for row in W],
                          "bias": [_rat(b) for b in bias]} for W, bias in _layers(reference)]
    cert["inputLow"] = [fraction_text(_exact(a)) for a in input_low]
    cert["inputHigh"] = [fraction_text(_exact(a)) for a in input_high]
    if splits is not None:
        cert["splits"] = list(splits)
    cert["gap"] = [_rat(_exact(g)) for g in gap]
    if name is not None:
        cert["name"] = name
    return cert


#: What is added to the gaps found in floating point, relative and absolute: far more than the
#: rounding of this search and of the checker.
ROOM, LEAST = Fraction(1, 10 ** 5), Fraction(1, 10 ** 9)
#: The significant digits of a gap in a certificate.
DIGITS = 5


def _above(v: float) -> Fraction:
    """A short decimal above ``v``."""
    x = Fraction(v) * (1 + (ROOM if v > 0 else -ROOM)) + LEAST
    if x == 0:
        return x
    k = DIGITS - 1 - math.floor(math.log10(abs(x)))
    return Fraction(math.ceil(x * Fraction(10) ** k)) / Fraction(10) ** k


def _halves(cell, ks):
    """The cells of a box split in ``ks`` equal parts along each input, in the order of the leaves
    of the proof, and the steps of the proof (with ``None`` for a leaf)."""
    lo, hi = cell
    for j, k in enumerate(ks):
        if k > 1:
            a, b = k // 2, k - k // 2
            m = lo[j] + (hi[j] - lo[j]) * a / k
            left = _halves((lo, [*hi[:j], m, *hi[j + 1:]]), [*ks[:j], a, *ks[j + 1:]])
            right = _halves(([*lo[:j], m, *lo[j + 1:]], hi), [*ks[:j], b, *ks[j + 1:]])
            return left[0] + right[0], [{"split": [0, j], "value": m}] + left[1] + right[1]
    return [cell], [None]


def quantized_graph_gap(*, nodes: Sequence[dict], reference: Sequence[dict],
                        tensors: Sequence[dict], input_scale, input_zero: int,
                        input_low: Sequence, input_high: Sequence, input_min: int = -128,
                        input_max: int = 127, input_error=Fraction(1, 2),
                        margins: Sequence[Sequence[int]] = (),
                        splits: Sequence[int] | None = None):
    """Bounds of the gap between an integer network graph and its original (needs numpy): a list
    with the gap of each output, and one with a bound for each pair ``(c, k)`` of ``margins`` of what
    output ``k`` gains on output ``c`` from the original to the integer network. The arguments are
    those of ``quantized_graph_gap_certificate``, and the numbers are close to those that the
    checker finds, not proved."""
    from ._int_gap_backward import Joint

    import numpy as np

    lo, hi = [_exact(a) for a in input_low], [_exact(a) for a in input_high]
    iops, ref = _expand_int(nodes, len(lo)), _expand(reference, len(lo))
    quant = (_exact(input_scale), input_zero, _exact(input_error), input_min, input_max)
    best = None
    for a, b in _halves((lo, hi), list(splits or [1] * len(lo)))[0]:
        J = Joint(iops, ref, tensors, quant, a, b)
        J.ranges()
        n = J.size[J.ends[0]]
        one = np.eye(n)
        rows = [*one, *-one, *(one[k] - one[c] for c, k in margins)]
        v = J.gains(rows)
        best = v if best is None else np.maximum(best, v)
    return ([float(max(a, b)) for a, b in zip(best[:n], best[n:2 * n])],
            [float(a) for a in best[2 * n:]])


def quantized_graph_gap_certificate(*, nodes: Sequence[dict], reference: Sequence[dict],
                                    tensors: Sequence[dict], input_scale, input_zero: int,
                                    input_low: Sequence, input_high: Sequence,
                                    input_min: int = -128, input_max: int = 127,
                                    input_error=None, gap: Sequence | None = None,
                                    margins: Sequence[Sequence] = (),
                                    splits: Sequence[int] | None = None,
                                    samples: Sequence | None = None,
                                    name: str | None = None) -> dict:
    """A ``quantized-net-gap`` certificate for an integer network graph with convolutions, residual
    additions and pooling: for every real input of the box, each output of the integer network, as a
    real number, is within ``gap[k]`` of that of the original at the same input.

    ``nodes`` are those of ``quantized_graph_proof_certificate``, ``reference`` those of
    ``net_graph_bounds_certificate``; ``tensors`` say which nodes of the two are the same, with the
    scale and the zero point of the integers: dictionaries with ``reference``, ``node``, ``scale``
    and ``zero``, in order, the outputs last. ``quantize_graph`` gives all three. The integer input
    is ``clamp(input_min, input_max, m)`` with ``m`` an integer within ``input_error`` (by default
    1/2: to nearest) of ``input_zero + x / input_scale``.

    ``margins``: pairs ``(c, k)`` of outputs, or triples with a bound: the certificate then also
    bounds what output ``k`` gains on output ``c``. Where the original prefers ``c`` to ``k`` by
    more than that, so does the integer network. ``splits`` cuts the box in equal parts along each input:
    of use with few inputs. ``samples``: pairs of an integer input and the output that the runtime
    gave. Gaps and bounds that are not given are found here (needs numpy; scipy keeps large sparse
    layers small)."""
    pairs = [(int(m[0]), int(m[1])) for m in margins]
    if gap is None or any(len(m) < 3 for m in margins):
        g, d = quantized_graph_gap(
            nodes=nodes, reference=reference, tensors=tensors, input_scale=input_scale,
            input_zero=input_zero, input_low=input_low, input_high=input_high,
            input_min=input_min, input_max=input_max, margins=pairs, splits=splits,
            input_error=Fraction(1, 2) if input_error is None else input_error)
        gap = [_above(v) for v in g] if gap is None else gap
        margins = [m if len(m) > 2 else (*p, _above(v)) for m, p, v in zip(margins, pairs, d)]
    lo, hi = [_exact(a) for a in input_low], [_exact(a) for a in input_high]
    cert: dict = {"kind": "quantized-net-gap", "inputScale": fraction_text(_exact(input_scale)),
                  "inputZero": input_zero, "inputMin": input_min, "inputMax": input_max}
    if input_error is not None:
        cert["inputError"] = fraction_text(_exact(input_error))
    cert["nodes"] = [dict(o) for o in nodes]
    cert["reference"] = [{k: v if k in ("op", "groups", "rows") else _lit(v)
                          for k, v in o.items()} for o in reference]
    cert["tensors"] = [dict(T, scale=fraction_text(read_fraction(T["scale"]))) for T in tensors]
    cert["inputLow"], cert["inputHigh"] = _lit(lo), _lit(hi)
    cert["gap"] = [fraction_text(_exact(v)) for v in gap]
    if margins:
        cert["margins"] = [{"class": c, "other": k, "bound": fraction_text(_exact(d))}
                           for c, k, d in margins]
    if samples:
        cert["samples"] = [{"input": [int(a) for a in x], "output": [int(a) for a in y]}
                           for x, y in samples]
    if splits is not None and any(k > 1 for k in splits):
        leaf = {"backward": [{}] * (2 * len(cert["gap"]) + len(margins))}
        cert["proof"] = []
        for st in _halves((lo, hi), list(splits))[1]:
            cert["proof"] += ([{"ranges": True}, leaf] if st is None else
                              [dict(st, value=fraction_text(st["value"]))])
    if name is not None:
        cert["name"] = name
    return cert
