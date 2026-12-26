"""Producers of neural network certificates: output bounds of a feed-forward ReLU network over a
box of inputs (``relu-bounds``), and proofs of a linear property of its output by case splits on
neurons with Farkas multipliers (``relu-proof``).

Weights given as floats are taken **exactly** (``Fraction(0.1)`` is the binary value the network
uses, not 1/10): the certificate is about the network as stored. A network from PyTorch::

    layers = [(m.weight.tolist(), m.bias.tolist()) for m in model if isinstance(m, nn.Linear)]

(ReLU between the linear layers, none after the last; normalisation of inputs and outputs must be
folded into the first and last layers). Floating-point inference rounds: ``relu-bounds`` is about
exact arithmetic (leave a margin), ``relu-float-bounds`` about the network run in a binary
floating-point format (``relu_float_bounds_certificate``).
"""

from __future__ import annotations

import bisect
import itertools
import math
from fractions import Fraction
from functools import cached_property
from typing import Mapping, Sequence

from ._common import _rat, fraction_text
from ._graph_functions import FUNCTIONS, bounds, value

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "relu_bounds",
    "relu_bounds_certificate",
    "relu_eval",
    "relu_float_bounds",
    "relu_float_bounds_certificate",
    "ReluCounterexample",
    "relu_proof_certificate",
    "QUANT_ROUNDINGS",
    "quantize_layer",
    "quantized_bounds",
    "quantized_eval",
    "quantized_net_bounds_certificate",
    "graph_bounds",
    "graph_eval",
    "net_graph_bounds_certificate",
    "graph_slopes",
    "net_graph_slopes_certificate",
]

Layers = Sequence[tuple[Sequence[Sequence], Sequence]]


def _exact(x) -> Fraction:
    return Fraction(x)


def _layers(layers: Layers) -> list[tuple[list[list[Fraction]], list[Fraction]]]:
    return [([[_exact(w) for w in row] for row in W], [_exact(b) for b in bias])
            for W, bias in layers]


def relu_eval(layers: Layers, x: Sequence) -> list[Fraction]:
    """The output of the network for the input ``x``, in exact arithmetic."""
    v = [_exact(a) for a in x]
    net = _layers(layers)
    for i, (W, b) in enumerate(net):
        v = [sum((w * a for w, a in zip(row, v)), Fraction(0)) + bi for row, bi in zip(W, b)]
        if i < len(net) - 1:
            v = [max(Fraction(0), a) for a in v]
    return v


def _ibp(net, lo: list[Fraction], hi: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    for i, (W, b) in enumerate(net):
        nlo, nhi = [], []
        for row, bi in zip(W, b):
            nlo.append(sum((w * (l if w >= 0 else u) for w, l, u in zip(row, lo, hi)),
                           Fraction(0)) + bi)
            nhi.append(sum((w * (u if w >= 0 else l) for w, l, u in zip(row, lo, hi)),
                           Fraction(0)) + bi)
        lo, hi = nlo, nhi
        if i < len(net) - 1:
            lo = [max(Fraction(0), a) for a in lo]
            hi = [max(Fraction(0), a) for a in hi]
    return lo, hi


def _cells(lo: list[Fraction], hi: list[Fraction], splits: Sequence[int]):
    parts = [[(l + (u - l) * i / k, l + (u - l) * (i + 1) / k) for i in range(k)]
             for l, u, k in zip(lo, hi, splits)]
    for cell in itertools.product(*parts):
        yield [p[0] for p in cell], [p[1] for p in cell]


def relu_bounds(layers: Layers, input_low: Sequence, input_high: Sequence,
                splits: Sequence[int] | None = None) -> tuple[list[Fraction], list[Fraction]]:
    """The bounds the ``relu-bounds`` checker computes: interval propagation on each cell of the
    split input box, the least lower and greatest upper bound over the cells."""
    net = _layers(layers)
    lo = [_exact(a) for a in input_low]
    hi = [_exact(a) for a in input_high]
    ks = list(splits) if splits is not None else [1] * len(lo)
    out_lo: list[Fraction] | None = None
    out_hi: list[Fraction] = []
    for cl, cu in _cells(lo, hi, ks):
        a, b = _ibp(net, cl, cu)
        if out_lo is None:
            out_lo, out_hi = a, b
        else:
            out_lo = [min(p, q) for p, q in zip(out_lo, a)]
            out_hi = [max(p, q) for p, q in zip(out_hi, b)]
    assert out_lo is not None
    return out_lo, out_hi


def relu_bounds_certificate(*, layers: Layers, input_low: Sequence, input_high: Sequence,
                            output_low: Sequence | None = None,
                            output_high: Sequence | None = None,
                            splits: Sequence[int] | None = None,
                            training: Sequence[Sequence] | None = None,
                            name: str | None = None) -> dict:
    """A ``relu-bounds`` certificate. Without claimed bounds, those computed by ``relu_bounds``
    are claimed (add a margin for floating-point inference yourself)."""
    if output_low is None or output_high is None:
        a, b = relu_bounds(layers, input_low, input_high, splits)
        output_low = a if output_low is None else output_low
        output_high = b if output_high is None else output_high
    cert: dict = {"kind": "relu-bounds",
                  "layers": [{"weights": [[_rat(_exact(w)) for w in row] for row in W],
                              "bias": [_rat(_exact(b)) for b in bias]} for W, bias in layers],
                  "inputLow": [_rat(_exact(a)) for a in input_low],
                  "inputHigh": [_rat(_exact(a)) for a in input_high]}
    if splits is not None:
        cert["splits"] = [int(k) for k in splits]
    cert["outputLow"] = [_rat(_exact(a)) for a in output_low]
    cert["outputHigh"] = [_rat(_exact(a)) for a in output_high]
    if training is not None:
        cert["training"] = [[_rat(_exact(a)) for a in t] for t in training]
    if name is not None:
        cert["name"] = name
    return cert


# ---------------------------------------------------------------------------------------------
# relu-float-bounds: the network run in floating point
# ---------------------------------------------------------------------------------------------

#: Binary formats: precision p and greatest exponent emax (IEEE 754-2019, clause 3.6;
#: bfloat16; E5M2 of the OCP 8-bit Floating Point Specification, Revision 1.0, Table 1).
FORMATS = {"binary16": (11, 15), "binary32": (24, 127), "binary64": (53, 1023),
           "bfloat16": (8, 127), "e5m2": (3, 15)}
#: E4M3 (OCP OFP8 Revision 1.0): the grid of precision 4 and emin -6, cut at 448 (``Fmt.e4m3``).
E4M3 = (Fraction(1, 16), Fraction(1, 1024), Fraction(448))


def _fmt(name: str, flush: bool = False) -> tuple[Fraction, Fraction, Fraction]:
    """``(u, eta, max)`` of a format, as in ``Englib.Float.Fmt.ofName``; with ``flush``, the
    least positive normal number added to ``eta`` (``Englib.Cert.fmtOfName``)."""
    if name == "e4m3":
        u, eta, big = E4M3
        return (u, eta + Fraction(1, 2 ** 6), big) if flush else E4M3
    if name not in FORMATS:
        raise ValueError(f"format {name!r}: use one of {', '.join(FORMATS)}, e4m3")
    p, emax = FORMATS[name]
    tiny = Fraction(1, 2 ** (emax - 1)) if flush else Fraction(0)
    return (Fraction(1, 2 ** p), Fraction(1, 2 ** (p + emax - 1)) + tiny,
            (2 - Fraction(2, 2 ** p)) * 2 ** emax)


def _log2(n: int) -> int:
    return n.bit_length() - 1 if n > 0 else 0


def _up(x: Fraction) -> Fraction:
    """``upQ``: ``x`` rounded up, keeping about 64 significant bits."""
    s = 2 ** max(0, 64 + _log2(x.denominator) - _log2(abs(x.numerator)))
    return Fraction(-((-x * s).__floor__()), s)


def _down(x: Fraction) -> Fraction:
    return -_up(-x)


def _ibp_float(net, lo, hi, fmt, prod="same", out=None):
    """Interval propagation with the rounding error of each row, as ``boundsF``; ``None`` if a
    row may overflow. ``fmt``: the sums; ``prod``: the products (``"same"``: ``fmt``; ``None``:
    exact); ``out``: the rounding of each output (``None``: none), each ``(u, eta, max)``."""
    u, eta, big = fmt
    for i, (W, b) in enumerate(net):
        nlo, nhi = [], []
        for row, bi in zip(W, b):
            n = min(len(row), len(lo))
            A = sum((max(abs(w * a), abs(w * h)) for w, a, h in zip(row, lo, hi)),
                    Fraction(0)) + abs(bi)
            if not n * u < 1:
                return None
            pu, pe, pbig = fmt if prod == "same" else (prod or (0, 0, A))
            P = _up(1 / (1 - n * u))
            A1 = (1 + pu) * A + n * pe
            if A > pbig or P * (A1 + n * eta) > big:
                return None
            err = (P - 1) * A1 + n * P * eta + pu * A + n * pe
            if out is not None:
                ou, oe, obig = out
                if A + err > obig:
                    return None
                err = err + ou * (A + err) + oe
            dlo = sum((w * (a if w >= 0 else h) for w, a, h in zip(row, lo, hi)), Fraction(0))
            dhi = sum((w * (h if w >= 0 else a) for w, a, h in zip(row, lo, hi)), Fraction(0))
            nlo.append(_down(dlo + bi - err))
            nhi.append(_up(dhi + bi + err))
        lo, hi = nlo, nhi
        if i < len(net) - 1:
            lo = [max(Fraction(0), a) for a in lo]
            hi = [max(Fraction(0), a) for a in hi]
    return lo, hi


def relu_float_bounds(layers: Layers, input_low: Sequence, input_high: Sequence,
                      splits: Sequence[int] | None = None, fmt: str = "binary32",
                      products: str | None = None, output: str | None = None,
                      subnormals: str = "keep") -> tuple[list[Fraction], list[Fraction]]:
    """The bounds the ``relu-float-bounds`` checker computes for the network run in the format
    ``fmt`` (``"binary16"``, ``"binary32"``, ``"binary64"``, ``"bfloat16"``, ``"e5m2"`` or
    ``"e4m3"``): interval propagation widened by the rounding error of each row, on each cell of
    the split input box. Mixed precision: ``products`` (``"exact"`` or a format; by default
    ``fmt``) and ``output`` (the format each output is rounded to; by default none).
    ``subnormals="flush"``: subnormal results may be flushed to zero."""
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
    out_lo: list[Fraction] | None = None
    out_hi: list[Fraction] = []
    for cl, cu in _cells(lo, hi, ks):
        r = _ibp_float(net, cl, cu, F, prod, out)
        if r is None:
            raise ValueError(f"on the cell from {cl} to {cu}, a value may overflow {fmt}")
        a, b = r
        if out_lo is None:
            out_lo, out_hi = a, b
        else:
            out_lo = [min(p, q) for p, q in zip(out_lo, a)]
            out_hi = [max(p, q) for p, q in zip(out_hi, b)]
    assert out_lo is not None
    return out_lo, out_hi


def relu_float_bounds_certificate(*, layers: Layers, input_low: Sequence, input_high: Sequence,
                                  fmt: str = "binary32", output_low: Sequence | None = None,
                                  output_high: Sequence | None = None,
                                  splits: Sequence[int] | None = None,
                                  training: Sequence[Sequence] | None = None,
                                  name: str | None = None, products: str | None = None,
                                  output: str | None = None, subnormals: str = "keep") -> dict:
    """A ``relu-float-bounds`` certificate: bounds on the outputs of the network run in the
    binary format ``fmt``, rounding to nearest, with its sums in any order (mixed precision:
    ``products`` and ``output``, as in ``relu_float_bounds``; ``subnormals="flush"`` if
    subnormal results may be flushed to zero). Without claimed bounds, those of
    ``relu_float_bounds`` are claimed."""
    if output_low is None or output_high is None:
        a, b = relu_float_bounds(layers, input_low, input_high, splits, fmt, products, output,
                                 subnormals)
        output_low = a if output_low is None else output_low
        output_high = b if output_high is None else output_high
    cert = relu_bounds_certificate(layers=layers, input_low=input_low, input_high=input_high,
                                   output_low=output_low, output_high=output_high,
                                   splits=splits, training=training, name=name)
    extra = {k: v for k, v in (("products", products), ("output", output),
                               ("subnormals", "flush" if subnormals == "flush" else None))
             if v is not None}
    return {"kind": "relu-float-bounds", "format": fmt, **extra,
            **{k: v for k, v in cert.items() if k != "kind"}}


# ---------------------------------------------------------------------------------------------
# quantized-net-bounds: networks in integer arithmetic
# ---------------------------------------------------------------------------------------------

#: The roundings of the requantisation (``NeuralNet.QRound``).
QUANT_ROUNDINGS = ("tiesToEven", "tiesUp", "tiesAway", "floor", "ceil", "towardZero")


def _qround(rounding: str, s: Fraction) -> int:
    """``QRound.toInt``: ``s`` rounded to an integer."""
    half = Fraction(1, 2)
    if rounding == "tiesToEven":
        return round(s)
    if rounding == "tiesUp":
        return math.floor(s + half)
    if rounding == "tiesAway":
        return -math.floor(-s + half) if s < 0 else math.floor(s + half)
    if rounding == "floor":
        return math.floor(s)
    if rounding == "ceil":
        return math.ceil(s)
    if rounding == "towardZero":
        return -math.floor(-s) if s < 0 else math.floor(s)
    raise ValueError(f"rounding {rounding!r}: use one of {', '.join(QUANT_ROUNDINGS)}")


def _qlayer(L: dict) -> dict:
    return {"W": [[_exact(w) for w in row] for row in L["weights"]],
            "b": [_exact(v) for v in L["bias"]], "zx": _exact(L["inputZero"]),
            "m": [_exact(v) for v in L["multiplier"]], "zy": _exact(L["outputZero"]),
            "lo": _exact(L["outputMin"]), "hi": _exact(L["outputMax"])}


def _clamp(lo, hi, x):
    return max(lo, min(hi, x))


def quantized_eval(layers: Sequence[dict], x: Sequence, rounding: str) -> list[int]:
    """The output of the quantised network (layers as in a ``quantized-net-bounds`` certificate)
    for the integer input ``x``, as ``NeuralNet.qEval``."""
    v = [_exact(a) for a in x]
    for L in map(_qlayer, layers):
        v = [_clamp(L["lo"], L["hi"], L["zy"] + _qround(rounding, m * (
            b + sum((w * (a - L["zx"]) for w, a in zip(row, v)), Fraction(0)))))
            for row, b, m in zip(L["W"], L["b"], L["m"])]
    return [int(a) for a in v]


def _qibp(net, lo, hi, rounding, acc):
    """``qBounds`` on one cell: ``None`` if an accumulator may overflow."""
    for L in net:
        zx = L["zx"]
        nlo, nhi = [], []
        for row, b, m in zip(L["W"], L["b"], L["m"]):
            terms = [(w * (a - zx), w * (h - zx)) for w, a, h in zip(row, lo, hi)]
            if abs(b) + sum(max(abs(p), abs(q)) for p, q in terms) > acc:
                return None
            dlo = sum((min(p, q) for p, q in terms), Fraction(0))
            dhi = sum((max(p, q) for p, q in terms), Fraction(0))
            nlo.append(_clamp(L["lo"], L["hi"], L["zy"] + _qround(rounding, m * (b + dlo))))
            nhi.append(_clamp(L["lo"], L["hi"], L["zy"] + _qround(rounding, m * (b + dhi))))
        lo, hi = nlo, nhi
    return lo, hi


def quantized_bounds(layers: Sequence[dict], input_low: Sequence, input_high: Sequence,
                     rounding: str, splits: Sequence[int] | None = None,
                     accumulator_bits: int = 32) -> tuple[list[Fraction], list[Fraction]]:
    """The bounds the ``quantized-net-bounds`` checker computes: exact interval propagation of
    the integer network on each cell of the split input box. Raises ``ValueError`` if an
    accumulator may leave its ``accumulator_bits`` range."""
    net = [_qlayer(L) for L in layers]
    lo = [_exact(a) for a in input_low]
    hi = [_exact(a) for a in input_high]
    ks = list(splits) if splits is not None else [1] * len(lo)
    acc = 2 ** (accumulator_bits - 1) - 1
    out_lo: list[Fraction] | None = None
    out_hi: list[Fraction] = []
    for cl, cu in _cells(lo, hi, ks):
        r = _qibp(net, cl, cu, rounding, acc)
        if r is None:
            raise ValueError(f"on the cell from {cl} to {cu}, an accumulator may overflow")
        a, b = r
        if out_lo is None:
            out_lo, out_hi = a, b
        else:
            out_lo = [min(p, q) for p, q in zip(out_lo, a)]
            out_hi = [max(p, q) for p, q in zip(out_hi, b)]
    assert out_lo is not None
    return out_lo, out_hi


def quantize_layer(weights, bias, input_scale, input_zero, output_scale, output_zero,
                   bits: int = 8, relu: bool = False, shift: int = 31) -> dict:
    """A layer of a ``quantized-net-bounds`` certificate from a float layer (``weights``,
    ``bias``) and the scales and zero points of its input and output: symmetric per-row weights
    in ``bits`` bits, biases in the accumulator's scale, and per-row multipliers
    ``input_scale · weight_scale / output_scale`` rounded to ``M₀ / 2^shift``. The clamp is the
    signed range of ``bits`` bits, from ``output_zero`` up with ``relu``. A producer's choice,
    not checked: the certificate is about the integer network that results."""
    qmax = 2 ** (bits - 1) - 1
    W, b, m = [], [], []
    for row, bi in zip(weights, bias):
        top = max(abs(Fraction(w)) for w in row) or Fraction(1)
        ws = top / qmax
        W.append([round(Fraction(w) / ws) for w in row])
        b.append(round(Fraction(bi) / (Fraction(input_scale) * ws)))
        scale = Fraction(input_scale) * ws / Fraction(output_scale)
        m.append(Fraction(round(scale * 2 ** shift), 2 ** shift))
    lo = output_zero if relu else -qmax - 1
    return {"weights": W, "bias": b, "inputZero": input_zero,
            "multiplier": [fraction_text(v) for v in m], "outputZero": output_zero,
            "outputMin": lo, "outputMax": qmax}


def quantized_net_bounds_certificate(*, layers: Sequence[dict], input_low: Sequence,
                                     input_high: Sequence, rounding: str,
                                     splits: Sequence[int] | None = None,
                                     accumulator_bits: int | None = None,
                                     output_low: Sequence | None = None,
                                     output_high: Sequence | None = None,
                                     name: str | None = None) -> dict:
    """A ``quantized-net-bounds`` certificate: bounds on the outputs of a quantised network run
    in integer arithmetic. Without claimed bounds, those of ``quantized_bounds`` are claimed."""
    if output_low is None or output_high is None:
        a, b = quantized_bounds(layers, input_low, input_high, rounding, splits,
                                accumulator_bits or 32)
        output_low = a if output_low is None else output_low
        output_high = b if output_high is None else output_high
    cert = {"kind": "quantized-net-bounds", "rounding": rounding}
    if accumulator_bits is not None:
        cert["accumulatorBits"] = accumulator_bits
    cert["layers"] = [{k: (v if isinstance(v, (list, str)) else fraction_text(v))
                       for k, v in L.items()} for L in layers]
    cert.update({"inputLow": [fraction_text(_exact(a)) for a in input_low],
                 "inputHigh": [fraction_text(_exact(a)) for a in input_high]})
    if splits is not None:
        cert["splits"] = list(splits)
    cert["outputLow"] = [fraction_text(_exact(a)) for a in output_low]
    cert["outputHigh"] = [fraction_text(_exact(a)) for a in output_high]
    if name is not None:
        cert["name"] = name
    return cert


# ---------------------------------------------------------------------------------------------
# net-graph-bounds: convolutions, batch norms, residual connections, max pooling
# ---------------------------------------------------------------------------------------------

#: The number 1 on the grid of ``ExpInt``, and the number of terms of its series.
_ONE, _TERMS = 2 ** 100, 26


def _exp_int(x: Fraction, up: bool) -> int:
    """``ExpInt.hi`` or ``ExpInt.lo``: a bound of ``e^x``, ``x >= 0``, in integers."""
    def div(a, b):
        return -(-a // b) if up else a // b

    k = 0 if x <= 1 else math.ceil(x).bit_length()
    r = div(x.numerator * _ONE, x.denominator << k)
    p = 2 * _ONE if up else _ONE
    for n in range(_TERMS, 0, -1):
        p = _ONE + div(r * p, n * _ONE)
    for _ in range(k):
        p = div(p * p, _ONE)
    return p


def _exp_up(q: Fraction) -> Fraction:
    """``NeuralNet.expUp``."""
    return Fraction(_exp_int(q, True), _ONE) if q >= 0 else Fraction(_ONE, _exp_int(-q, False))


def _exp_dn(q: Fraction) -> Fraction:
    """``NeuralNet.expDn``."""
    return Fraction(_exp_int(q, False), _ONE) if q >= 0 else Fraction(_ONE, _exp_int(-q, True))


def _sig_lo(a: Fraction) -> Fraction:
    return 1 / (1 + _exp_up(-a))


def _sig_hi(b: Fraction) -> Fraction:
    return 1 / (1 + _exp_dn(-b))


def _soft_lo(l, u):
    su = sum((_exp_up(b) for b in u), Fraction(0))
    return [1 / (1 + _exp_up(-a) * (su - _exp_up(b))) for a, b in zip(l, u)]


def _soft_hi(l, u):
    sl = sum((_exp_dn(a) for a in l), Fraction(0))
    out = []
    for a, b in zip(l, u):
        d = 1 + _exp_dn(-b) * (sl - _exp_dn(a))
        out.append(1 / d if d > 0 else Fraction(1))
    return out


def _pair(v, d):
    return tuple(v) if v is not None else d


def _expand(nodes: Sequence[dict], n: int) -> list[tuple]:
    """The operations of ``Cert.readOp``: ``("affine", src, rows, bias)``, ``("relu", src)``,
    ``("leaky", src, a)``, ``("add", a, b)``, ``("mul", a, b)``, ``("max", src, groups)``,
    ``("softmax", src)`` (``("softmax", src, n)`` by rows of ``n`` entries) or ``(kind, src)`` for a
    function of ``FUNCTIONS``."""
    sizes, ops = [n], []
    for k, o in enumerate(nodes):
        src = o.get("input", k)
        m = sizes[src]
        op = o["op"]
        if op == "dense":
            rows = [[(j, Fraction(w)) for j, w in enumerate(row) if Fraction(w) != 0]
                    for row in o["weights"]]
            ops.append(("affine", src, rows, [Fraction(b) for b in o["bias"]]))
            size = len(rows)
        elif op == "sparse":
            rows = [[(j, Fraction(w)) for j, w in row] for row in o["rows"]]
            ops.append(("affine", src, rows, [Fraction(b) for b in o["bias"]]))
            size = len(rows)
        elif op == "conv2d":
            C, H, W = o["channels"], o["height"], o["width"]
            K = o["kernel"]
            kh, kw = len(K[0][0]), len(K[0][0][0])
            sh, sw = _pair(o.get("stride"), (1, 1))
            ph, pw = _pair(o.get("padding"), (0, 0))
            oh, ow = (H + 2 * ph - kh) // sh + 1, (W + 2 * pw - kw) // sw + 1
            rows, bias = [], []
            for a, ko in enumerate(K):
                for y in range(oh):
                    for x in range(ow):
                        row = []
                        for c in range(C):
                            for i in range(kh):
                                for j in range(kw):
                                    w = Fraction(ko[c][i][j])
                                    iy, ix = y * sh + i, x * sw + j
                                    if w != 0 and ph <= iy < H + ph and pw <= ix < W + pw:
                                        row.append(((c * H + iy - ph) * W + ix - pw, w))
                        rows.append(row)
                        bias.append(Fraction(o["bias"][a]))
            ops.append(("affine", src, rows, bias))
            size = len(rows)
        elif op == "scale":
            C = o["channels"]
            per = m // C
            ops.append(("affine", src, [[(k2, Fraction(o["scale"][k2 // per]))] for k2 in range(m)],
                        [Fraction(o["shift"][k2 // per]) for k2 in range(m)]))
            size = m
        elif op == "softmax" and "row" in o:
            if o["row"] < 1 or m % o["row"]:
                raise ValueError(f"nodes[{k}].row: must divide the {m} entries of its input")
            ops.append(("softmax", src, o["row"]))
            size = m
        elif op in ("relu", "sigmoid", "tanh", "softmax"):
            ops.append((op, src))
            size = m
        elif op in FUNCTIONS:
            ops.append((FUNCTIONS[op], src))
            size = m
        elif op == "leakyRelu":
            ops.append(("leaky", src, Fraction(o["slope"])))
            size = m
        elif op in ("add", "mul"):
            a, b = o["inputs"]
            if sizes[a] != sizes[b]:
                raise ValueError(f"nodes[{k}].inputs: {sizes[a]} and {sizes[b]} entries")
            ops.append((op, a, b))
            size = sizes[a]
        elif op == "maxpool2d":
            C, H, W = o["channels"], o["height"], o["width"]
            kh, kw = o["size"]
            sh, sw = _pair(o.get("stride"), (kh, kw))
            oh, ow = (H - kh) // sh + 1, (W - kw) // sw + 1
            groups = [[(c * H + y * sh + i) * W + x * sw + j for i in range(kh) for j in range(kw)]
                      for c in range(C) for y in range(oh) for x in range(ow)]
            ops.append(("max", src, groups))
            size = len(groups)
        elif op == "maxpool":
            groups = [list(g) for g in o["groups"]]
            if not groups or not all(g and all(0 <= i < m for i in g) for g in groups):
                raise ValueError(f"nodes[{k}].groups: nonempty groups of indices below {m}")
            ops.append(("max", src, groups))
            size = len(groups)
        elif op == "globalMaxPool":
            if not 0 < o["channels"] <= m or m % o["channels"]:
                raise ValueError(f"nodes[{k}].channels: must divide the {m} entries of its input")
            per = m // o["channels"]
            groups = [list(range(c * per, (c + 1) * per)) for c in range(o["channels"])]
            ops.append(("max", src, groups))
            size = len(groups)
        else:
            raise ValueError(f"nodes[{k}].op: unknown operation {op!r}")
        sizes.append(size)
    return ops


def _rows(op, v):
    """The rows of a softmax."""
    n = op[2] if len(op) > 2 else len(v)
    return [v[i:i + n] for i in range(0, len(v), n)]


def _softmax(v):
    top = max(float(a) for a in v)
    e = [math.exp(float(a) - top) for a in v]
    return [Fraction(t / sum(e)) for t in e]


def _leaky(a, x):
    return x if x >= 0 else a * x


def _leaky_lo(a, lo, hi):
    """``NeuralNet.leakyLo``: the least leaky ReLU of slope ``a`` over ``[lo, hi]``."""
    if a >= 0:
        return _leaky(a, lo)
    if lo >= 0:
        return lo
    return a * hi if hi <= 0 else Fraction(0)


def _leaky_hi(a, lo, hi):
    """``NeuralNet.leakyHi``: the greatest leaky ReLU of slope ``a`` over ``[lo, hi]``."""
    return _leaky(a, hi) if a >= 0 else max(_leaky(a, lo), _leaky(a, hi))


def _graph_run(ops, first, step, every=False):
    vals = [first]
    for op in ops:
        vals.append(step(vals, op))
    return vals if every else vals[-1]


def graph_eval(nodes: Sequence[dict], x: Sequence) -> list[Fraction]:
    """The output of a network graph (nodes as in a ``net-graph-bounds`` certificate) for the
    input ``x``, as ``NeuralNet.gEval``: in exact arithmetic, except the sigmoid, tanh, softmax,
    exponential, sine and cosine, computed in floating point (a test of the producer, not a
    bound)."""
    def step(vals, op):
        kind, src = op[0], op[1]
        v = vals[src]
        if kind == "affine":
            return [b + sum((w * v[j] for j, w in row), Fraction(0))
                    for row, b in zip(op[2], op[3])]
        if kind == "relu":
            return [max(Fraction(0), a) for a in v]
        if kind == "sigmoid":
            return [Fraction(1 / (1 + math.exp(-float(a)))) for a in v]
        if kind == "tanh":
            return [Fraction(math.tanh(float(a))) for a in v]
        if kind == "softmax":
            return [y for r in _rows(op, v) for y in _softmax(r)]
        if kind == "mul":
            return [p * q for p, q in zip(vals[op[1]], vals[op[2]])]
        if kind in FUNCTIONS.values():
            return [value(kind, a) for a in v]
        if kind == "leaky":
            return [_leaky(op[2], a) for a in v]
        if kind == "add":
            return [p + q for p, q in zip(vals[op[1]], vals[op[2]])]
        return [max(v[j] for j in g) for g in op[2]]
    return _graph_run(_expand(nodes, len(x)), [_exact(a) for a in x], step)


def _graph_box(ops, lo, hi, every=False):
    def step(vals, op):
        kind, src = op[0], op[1]
        l, u = vals[src]
        if kind == "affine":
            return ([b + sum((w * (l[j] if w >= 0 else u[j]) for j, w in row), Fraction(0))
                     for row, b in zip(op[2], op[3])],
                    [b + sum((w * (u[j] if w >= 0 else l[j]) for j, w in row), Fraction(0))
                     for row, b in zip(op[2], op[3])])
        if kind == "relu":
            return [max(Fraction(0), a) for a in l], [max(Fraction(0), a) for a in u]
        if kind == "sigmoid":
            return [_sig_lo(a) for a in l], [_sig_hi(b) for b in u]
        if kind == "tanh":
            return [2 * _sig_lo(2 * a) - 1 for a in l], [2 * _sig_hi(2 * b) - 1 for b in u]
        if kind == "softmax":
            rows = list(zip(_rows(op, l), _rows(op, u)))
            return [y for a, b in rows for y in _soft_lo(a, b)], \
                [y for a, b in rows for y in _soft_hi(a, b)]
        if kind == "mul":
            (la, ua), (lb, ub) = vals[op[1]], vals[op[2]]
            rs = [_imul(*t) for t in zip(la, ua, lb, ub)]
            return [r[0] for r in rs], [r[1] for r in rs]
        if kind in FUNCTIONS.values():
            rs = [bounds(kind, a, b, _exp_dn, _exp_up) for a, b in zip(l, u)]
            return [r[0] for r in rs], [r[1] for r in rs]
        if kind == "leaky":
            return ([_leaky_lo(op[2], a, b) for a, b in zip(l, u)],
                    [_leaky_hi(op[2], a, b) for a, b in zip(l, u)])
        if kind == "add":
            (la, ua), (lb, ub) = vals[op[1]], vals[op[2]]
            return [p + q for p, q in zip(la, lb)], [p + q for p, q in zip(ua, ub)]
        return [max(l[j] for j in g) for g in op[2]], [max(u[j] for j in g) for g in op[2]]
    return _graph_run(ops, (lo, hi), step, every)


def graph_bounds(nodes: Sequence[dict], input_low: Sequence, input_high: Sequence,
                 splits: Sequence[int] | None = None) -> tuple[list[Fraction], list[Fraction]]:
    """The bounds the ``net-graph-bounds`` checker computes: interval propagation through the
    graph on each cell of the split input box, the least lower and greatest upper bound."""
    lo = [_exact(a) for a in input_low]
    hi = [_exact(a) for a in input_high]
    ops = _expand(nodes, len(lo))
    ks = list(splits) if splits is not None else [1] * len(lo)
    out_lo: list[Fraction] | None = None
    out_hi: list[Fraction] = []
    for cl, cu in _cells(lo, hi, ks):
        a, b = _graph_box(ops, cl, cu)
        if out_lo is None:
            out_lo, out_hi = a, b
        else:
            out_lo = [min(p, q) for p, q in zip(out_lo, a)]
            out_hi = [max(p, q) for p, q in zip(out_hi, b)]
    assert out_lo is not None
    return out_lo, out_hi


def _lit(v):
    if isinstance(v, (list, tuple)):
        return [_lit(a) for a in v]
    if isinstance(v, (int, str)) and not isinstance(v, bool):
        return v
    return fraction_text(_exact(v))


def net_graph_bounds_certificate(*, nodes: Sequence[dict], input_low: Sequence,
                                 input_high: Sequence, splits: Sequence[int] | None = None,
                                 output_low: Sequence | None = None,
                                 output_high: Sequence | None = None,
                                 training: Sequence[Sequence] | None = None,
                                 name: str | None = None) -> dict:
    """A ``net-graph-bounds`` certificate: bounds on the outputs of a network graph over a box
    of inputs. Without claimed bounds, those of ``graph_bounds`` are claimed."""
    if output_low is None or output_high is None:
        a, b = graph_bounds(nodes, input_low, input_high, splits)
        output_low = a if output_low is None else output_low
        output_high = b if output_high is None else output_high
    cert: dict = {"kind": "net-graph-bounds",
                  "nodes": [{k: _lit(v) for k, v in o.items()} for o in nodes],
                  "inputLow": _lit(list(input_low)), "inputHigh": _lit(list(input_high))}
    if splits is not None:
        cert["splits"] = list(splits)
    cert["outputLow"] = _lit(list(output_low))
    cert["outputHigh"] = _lit(list(output_high))
    if training is not None:
        cert["training"] = _lit([list(t) for t in training])
    if name is not None:
        cert["name"] = name
    return cert


# ---------------------------------------------------------------------------------------------
# net-graph-slopes: monotonicity and Lipschitz bounds
# ---------------------------------------------------------------------------------------------

def _imul(a, b, c, d):
    ps = (a * c, a * d, b * c, b * d)
    return min(ps), max(ps)


def _at(row, j):
    return row[j] if j < len(row) else Fraction(0)


def _rowof(S, k):
    return S[k] if k < len(S) else []


def _relu_t(lo, hi):
    if lo >= 0:
        return Fraction(1), Fraction(1)
    if hi <= 0:
        return Fraction(0), Fraction(0)
    return Fraction(0), Fraction(1)


def _leaky_t(a, lo, hi):
    if lo >= 0:
        return Fraction(1), Fraction(1)
    if hi <= 0:
        return a, a
    return min(a, Fraction(1)), max(a, Fraction(1))


def graph_slopes(nodes: Sequence[dict], input_low: Sequence, input_high: Sequence
                 ) -> tuple[list[list[Fraction]], list[list[Fraction]]]:
    """The slope bounds the ``net-graph-slopes`` checker computes (``NeuralNet.outSlopes``): for
    each output, the least and the greatest slope with respect to each input over the box.
    Raises ``ValueError`` on a softmax."""
    lo = [_exact(a) for a in input_low]
    hi = [_exact(a) for a in input_high]
    n = len(lo)
    ops = _expand(nodes, n)
    ident = [[Fraction(1) if j == k else Fraction(0) for j in range(n)] for k in range(n)]
    if any(op[0] == "softmax" for op in ops):
        raise ValueError("softmax has no slope bounds here")
    boxes = _graph_box(ops, lo, hi, every=True)
    slopes = [(ident, ident)]
    for op in ops:
        kind, src = op[0], op[1]
        SL, SH = slopes[src]
        l, u = boxes[src]
        if kind == "affine":
            rows = op[2]
            new = ([[sum(((w * _at(_rowof(SL, i), j) if w >= 0 else w * _at(_rowof(SH, i), j))
                         for i, w in row), Fraction(0)) for j in range(n)] for row in rows],
                   [[sum(((w * _at(_rowof(SH, i), j) if w >= 0 else w * _at(_rowof(SL, i), j))
                         for i, w in row), Fraction(0)) for j in range(n)] for row in rows])
        elif kind in ("relu", "leaky", "sigmoid", "tanh", *FUNCTIONS.values()):
            def T(k):
                if kind == "square":
                    return 2 * l[k], 2 * u[k]
                if kind == "exp":
                    return _exp_dn(l[k]), _exp_up(u[k])
                if kind == "recip":
                    a, b = -1 / (l[k] * l[k]), -1 / (u[k] * u[k])
                    return (a, b) if l[k] > 0 else (b, a)
                if kind in ("sin", "cos"):
                    return Fraction(-1), Fraction(1)
                if kind == "relu":
                    return _relu_t(l[k], u[k])
                if kind == "leaky":
                    return _leaky_t(op[2], l[k], u[k])
                return (Fraction(0), Fraction(1, 4) if kind == "sigmoid" else Fraction(1))
            pairs = [[_imul(*T(k), _at(_rowof(SL, k), j), _at(_rowof(SH, k), j))
                      for j in range(n)] for k in range(len(l))]
            new = ([[p[0] for p in r] for r in pairs], [[p[1] for p in r] for r in pairs])
        elif kind in ("add", "mul"):
            (AL, AH), (BL, BH) = slopes[op[1]], slopes[op[2]]
            m = len(boxes[op[1]][0])
            if kind == "mul":
                def scale(box, L, H):
                    ps = [[_imul(box[0][k], box[1][k], _at(_rowof(L, k), j), _at(_rowof(H, k), j))
                           for j in range(n)] for k in range(m)]
                    return [[p[0] for p in r] for r in ps], [[p[1] for p in r] for r in ps]
                (AL, AH), (BL, BH) = (scale(boxes[op[2]], AL, AH), scale(boxes[op[1]], BL, BH))
            new = ([[_at(_rowof(AL, k), j) + _at(_rowof(BL, k), j) for j in range(n)]
                    for k in range(m)],
                   [[_at(_rowof(AH, k), j) + _at(_rowof(BH, k), j) for j in range(n)]
                    for k in range(m)])
        else:
            new = ([[min(_at(_rowof(SL, i), j) for i in g) for j in range(n)] for g in op[2]],
                   [[max(_at(_rowof(SH, i), j) for i in g) for j in range(n)] for g in op[2]])
        slopes.append(new)
    return slopes[-1]


def net_graph_slopes_certificate(*, nodes: Sequence[dict], input_low: Sequence,
                                 input_high: Sequence, lipschitz=None,
                                 monotone: Sequence[dict] | None = None,
                                 digits: int = 6, training: Sequence[Sequence] | None = None,
                                 name: str | None = None) -> dict:
    """A ``net-graph-slopes`` certificate. ``lipschitz``: a matrix (outputs × inputs), or
    ``True`` to claim the computed bounds rounded up to ``digits`` decimals. ``monotone``:
    claims ``{"output", "input", "direction"}``."""
    cert: dict = {"kind": "net-graph-slopes",
                  "nodes": [{k: _lit(v) for k, v in o.items()} for o in nodes],
                  "inputLow": _lit(list(input_low)), "inputHigh": _lit(list(input_high))}
    if lipschitz is True:
        SL, SH = graph_slopes(nodes, input_low, input_high)
        q = 10 ** digits
        lipschitz = [[Fraction(math.ceil(max(-a, b) * q), q) for a, b in zip(rl, rh)]
                     for rl, rh in zip(SL, SH)]
    if lipschitz is not None:
        cert["lipschitz"] = _lit([list(r) for r in lipschitz])
    if monotone is not None:
        cert["monotone"] = [dict(m) for m in monotone]
    if training is not None:
        cert["training"] = _lit([list(t) for t in training])
    if name is not None:
        cert["name"] = name
    return cert


# ---------------------------------------------------------------------------------------------
# relu-proof: case splits on neurons, Farkas multipliers at the leaves
# ---------------------------------------------------------------------------------------------


def _simplex_max(M, r, c, eps=1e-9):
    """``max c·x`` subject to ``M x = r``, ``x ≥ 0`` (dense, floats, Bland's rule). Returns
    ``(status, x, y)``: ``status`` is ``"optimal"`` (``y`` the dual values of the rows) or
    ``"infeasible"`` (``y`` the dual values of the first phase, a Farkas vector). Not trusted:
    the certificate is checked exactly."""
    m, n = len(M), len(c)
    sign = [-1.0 if r[i] < 0 else 1.0 for i in range(m)]
    T = [[sign[i] * v for v in M[i]] + [1.0 if k == i else 0.0 for k in range(m)] + [sign[i] * r[i]]
         for i in range(m)]
    basis = [n + i for i in range(m)]
    width = n + m

    def pivot(row, col):
        pv = T[row][col]
        T[row] = [v / pv for v in T[row]]
        for i in range(m):
            if i != row and T[i][col] != 0.0:
                f = T[i][col]
                Ti, Tr = T[i], T[row]
                T[i] = [a - f * b for a, b in zip(Ti, Tr)]
        basis[row] = col

    def run(obj, allowed):
        for _ in range(50 * (m + width)):
            cb = [obj[b] for b in basis]
            enter = None
            for j in range(allowed):
                if j in basis:
                    continue
                rc = obj[j] - sum(cb[i] * T[i][j] for i in range(m) if T[i][j] != 0.0)
                if rc > eps:
                    enter = j
                    break
            if enter is None:
                return True
            best, row = None, None
            for i in range(m):
                if T[i][enter] > eps:
                    ratio = T[i][-1] / T[i][enter]
                    if best is None or ratio < best - 1e-12 or (abs(ratio - best) <= 1e-12
                                                                  and basis[i] < basis[row]):
                        best, row = ratio, i
            if row is None:
                return False
            pivot(row, enter)
        return False

    def duals(obj):
        cb = [obj[b] for b in basis]
        return [sign[k] * sum(cb[i] * T[i][n + k] for i in range(m)) for k in range(m)]

    phase1 = [0.0] * n + [-1.0] * m
    run(phase1, width)
    if sum(T[i][-1] for i in range(m) if basis[i] >= n) > 1e-7:
        return "infeasible", None, duals(phase1)
    for i in range(m):                      # drive artificial variables out of the basis
        if basis[i] >= n:
            for j in range(n):
                if abs(T[i][j]) > 1e-9 and j not in basis:
                    pivot(i, j)
                    break
    obj = list(c) + [0.0] * m
    run(obj, n)
    x = [0.0] * n
    for i, b in enumerate(basis):
        if b < n:
            x[b] = T[i][-1]
    return "optimal", x, duals(obj)


def _ceil_grid(v: Fraction, den: int = 10 ** 9) -> Fraction:
    return Fraction(math.ceil(v * den), den)


def _floor_grid(v: Fraction, den: int = 10 ** 9) -> Fraction:
    return Fraction(math.floor(v * den), den)


#: The factors by which a Farkas vector of an empty region is tried: any positive multiple of it is
#: one, and a claim to prove there (with a constant below 0) may need a large one.
_FARKAS_SCALES = (1, 1e2, 1e4, 1e6, 1e9)


def _highs(S, B, coef, facts):
    """``_ReluSearch.lp`` by HiGHS (``scipy.optimize.linprog``), or None if SciPy is missing or
    HiGHS stops without an answer (the pure-Python simplex is then tried).

    HiGHS says that a region is empty without giving the Farkas vector. A second program finds it:
    the point that violates the facts by the least total amount, which is above 0. Its dual values
    combine the facts into a form that is at least that amount over the intervals."""
    try:
        import numpy as np
        from scipy.optimize import linprog
        from scipy.sparse import coo_matrix, hstack, identity
    except ImportError:
        return None
    nf, nv = len(facts), len(S.keys)
    bounds = np.array([(float(B[k][0]), float(B[k][1])) for k in S.keys])
    if not nf or (bounds[:, 0] > bounds[:, 1]).any():
        return None
    entries = [(i, S.col[key], float(v)) for i, f in enumerate(facts) for key, v in f[4][0].items()]
    rows, cols, vals = zip(*entries) if entries else ((), (), ())
    A = coo_matrix((vals, (rows, cols)), shape=(nf, nv)).tocsr()     # fact i: A_i · V + k_i ≥ 0
    b = np.array([-float(f[4][1]) for f in facts])
    eq = np.array([f[3] for f in facts])
    ub = ~eq

    def solve(c, A, bounds):
        res = linprog(c, A_ub=-A[ub] if ub.any() else None, b_ub=-b[ub] if ub.any() else None,
                      A_eq=A[eq] if eq.any() else None, b_eq=b[eq] if eq.any() else None,
                      bounds=bounds, method="highs")
        if res.status != 0:
            return res, None
        mult = np.zeros(nf)
        if eq.any():
            mult[eq] = res.eqlin.marginals
        if ub.any():
            mult[ub] = -res.ineqlin.marginals
        return res, mult

    c = np.zeros(nv)
    for key, v in coef.items():
        c[S.col[key]] = float(v)
    res, mult = solve(c, A, bounds)
    if mult is not None:
        point = {k: float(res.x[i]) for i, k in enumerate(S.keys)}
        return "optimal", facts, [mult.tolist()], point
    if res.status != 2:                     # 2: the region is empty
        return None
    one = identity(nf, format="csr")
    free = np.column_stack([np.zeros(2 * nf), np.full(2 * nf, np.inf)])
    _, mult = solve(np.concatenate([np.zeros(nv), np.ones(2 * nf)]),
                    hstack([A, one, -one], format="csr"), np.vstack([bounds, free]))
    if mult is None:
        return None
    return "infeasible", facts, [(mult * K).tolist() for K in _FARKAS_SCALES], None


class ReluCounterexample(ValueError):
    """What ``relu_proof_certificate`` was asked to prove is false: the input ``input`` (exact
    fractions, in the input set) gives an output that breaks it."""

    def __init__(self, x: Sequence[Fraction], message: str):
        self.input = list(x)
        super().__init__(message)


#: The variable of the linear programs of ``any_of``: by how much every claim is broken. It is not
#: a variable of the network, and never appears in a certificate.
_SLACK = (-1, 0)


class _ReluSearch:
    """The intervals, the facts and the linear programs of ``relu-proof``, as the checker defines
    them (``Englib.Core.NeuralNet.Farkas``). A table of intervals ``B`` maps each variable
    ``(2ℓ, j)`` (input of layer ℓ) and ``(2ℓ + 1, j)`` (output of its affine map) to ``(l, u)``.
    ``claims`` lists the claims ``(c, d)``, each ``c · y ≤ d``; ``cons`` the input constraints
    ``(a, b)``, each ``a · x ≤ b``; ``any_of`` the claims ``(a, c, d, strict)`` of which one must
    hold, ``a · x + c · y ≤ d``: the facts then say that each is broken."""

    def __init__(self, net, lo, hi, claims, cons=(), any_of=()):
        self.net, self.lo, self.hi = net, lo, hi
        self.any_of = list(any_of)
        self.claims, self.cons = list(claims), list(cons)
        self.nL = len(net)

    @cached_property
    def B0(self):
        """The intervals at the root (``initB``), computed when a linear program needs them."""
        net, lo, hi = self.net, self.lo, self.hi
        B = {(0, j): (a, b) for j, (a, b) in enumerate(zip(lo, hi))}
        bl, bh = lo, hi
        for ell, (W, b) in enumerate(net):
            al = [sum((w * (l if w >= 0 else u) for w, l, u in zip(row, bl, bh)), Fraction(0)) + bi
                  for row, bi in zip(W, b)]
            ah = [sum((w * (u if w >= 0 else l) for w, l, u in zip(row, bl, bh)), Fraction(0)) + bi
                  for row, bi in zip(W, b)]
            for j, (a, h) in enumerate(zip(al, ah)):
                B[(2 * ell + 1, j)] = (a, h)
            if ell + 1 < self.nL:
                bl = [max(Fraction(0), a) for a in al]
                bh = [max(Fraction(0), a) for a in ah]
                for j, (a, h) in enumerate(zip(bl, bh)):
                    B[(2 * ell + 2, j)] = (a, h)
        if self.any_of:                     # large enough never to bind
            last = 2 * (self.nL - 1) + 1
            size = Fraction(1)
            for a, c, d, _ in self.any_of:
                size += abs(d)
                for ell, v in ((0, a), (last, c)):
                    size += sum((abs(w) * max(abs(e) for e in B[(ell, t)])
                                 for t, w in enumerate(v)), Fraction(0))
            B[_SLACK] = (-size, size)
        return B

    @cached_property
    def keys(self):
        """The variables, in the order of the columns of the linear programs."""
        return sorted(self.B0)

    @cached_property
    def col(self):
        """The column of each variable."""
        return {k: i for i, k in enumerate(self.keys)}

    def narrow(self, B, k, p):
        """``narrow`` of the checker: ``V k`` in ``p``, and ``a = max(0, z)`` with ``z``."""
        B = dict(B)
        l, u = B.get(k, (Fraction(0), Fraction(0)))
        q = (max(l, p[0]), min(u, p[1]))
        if k in B:
            B[k] = q
        if k[0] % 2 == 1 and k[0] // 2 + 1 < self.nL:
            k2 = (k[0] + 1, k[1])
            l2, u2 = B.get(k2, (Fraction(0), Fraction(0)))
            if k2 in B:
                B[k2] = (max(l2, max(q[0], 0)), min(u2, max(q[1], 0)))
        return B

    def unstable(self, B):
        return [(ell, j) for ell in range(self.nL - 1) for j in range(len(self.net[ell][1]))
                if B[(2 * ell + 1, j)][0] < 0 < B[(2 * ell + 1, j)][1]]

    def facts(self, B):
        """The facts usable under ``B``: ``(kind, ℓ, j, equality, form)``, a form being
        ``({key: coefficient}, constant)``."""
        out = []
        for ell, (W, b) in enumerate(self.net):
            for j, (row, bj) in enumerate(zip(W, b)):
                f = {(2 * ell + 1, j): Fraction(1)}
                for i, w in enumerate(row):
                    f[(2 * ell, i)] = f.get((2 * ell, i), 0) - w
                out.append((0, ell, j, True, (f, -bj)))
            if ell + 1 == self.nL:
                break
            for j in range(len(b)):
                l, u = B[(2 * ell + 1, j)]
                relu = ({(2 * ell + 2, j): Fraction(1), (2 * ell + 1, j): Fraction(-1)},
                        Fraction(0))
                if l >= 0:
                    out.append((3, ell, j, True, relu))
                elif u > 0:
                    s = u / (u - l)
                    out.append((1, ell, j, False, relu))
                    out.append((2, ell, j, False,
                                ({(2 * ell + 1, j): s, (2 * ell + 2, j): Fraction(-1)}, -s * l)))
        for i, (a, b) in enumerate(self.cons):      # b − a · x ≥ 0
            f: dict = {}
            for t, w in enumerate(a):
                if w != 0:
                    f[(0, t)] = f.get((0, t), 0) - w
            out.append((4, 0, i, False, (f, b)))
        last = 2 * (self.nL - 1) + 1
        for i, (a, c, d, _) in enumerate(self.any_of):      # a · x + c · y − d ≥ 0
            f = {(ell, t): w for ell, v in ((0, a), (last, c)) for t, w in enumerate(v) if w != 0}
            out.append((5, 0, i, False, (f, -d)))
        return out

    def broken(self, x):
        """Whether the input ``x`` (exact) breaks every claim of ``any_of``."""
        y = relu_eval(self.net, x)
        for a, c, d, strict in self.any_of:
            v = sum((p * q for p, q in zip(a, x)), Fraction(0)) + sum(
                (p * q for p, q in zip(c, y)), Fraction(0))
            if v < d or (v == d and not strict):
                return False
        return True

    def exclude(self, B):
        """Multipliers showing that no input at ``B`` breaks every claim of ``any_of``, or
        ``(None, values at the optimum)``. The linear program looks for the input that breaks all
        the claims by the most; its dual values weight the broken claims."""
        facts = self.facts(B)
        slack = [(kd, ell, j, eq, ({**f, _SLACK: Fraction(-1)}, k)) if kd == 5
                 else (kd, ell, j, eq, (f, k)) for kd, ell, j, eq, (f, k) in facts]
        _, _, cands, vals = self.lp(B, {_SLACK: Fraction(-1)}, slack)
        for cand in cands:
            mult = self._exact(facts, cand)
            rest = self.low(B, ({}, Fraction(0)), facts, mult)
            if rest > 0 or (rest == 0 and any(
                    f[0] == 5 and m > 0 and not self.any_of[f[2]][3]
                    for f, m in zip(facts, mult))):
                return self._entries(facts, mult), None
        return None, vals

    def target(self, i=0):
        """Claim ``i`` as a form: ``d − c · y``."""
        c, d = self.claims[i]
        last = 2 * (self.nL - 1) + 1
        return {(last, j): -cj for j, cj in enumerate(c)}, d

    def inside(self, x):
        """Whether the input ``x`` (exact) lies in the box and meets the input constraints."""
        return (all(l <= a <= u for a, l, u in zip(x, self.lo, self.hi))
                and all(sum((w * a for w, a in zip(row, x)), Fraction(0)) <= b
                        for row, b in self.cons))

    @staticmethod
    def low(B, form, facts, mult):
        """The checker's lower bound of ``form − Σ m · fact`` over the intervals ``B``."""
        coef, const = form
        coef = dict(coef)
        for (_kd, _ell, _j, _eq, (f, k)), m in zip(facts, mult):
            for key, v in f.items():
                coef[key] = coef.get(key, 0) - m * v
            const -= m * k
        total = const
        for key, v in coef.items():
            lo, hi = B.get(key, (Fraction(0), Fraction(0)))
            total += v * lo if v >= 0 else v * hi
        return total

    def lp(self, B, coef, facts=None):
        """Minimise ``Σ coef · V`` over the relaxation at ``B``. Returns ``(status, facts,
        candidate multipliers, values of the variables at the optimum)``. Uses HiGHS through
        SciPy when it is installed, else a simplex in pure Python. ``facts``: those to use, by
        default the ones that hold at ``B``."""
        if facts is None:
            facts = self.facts(B)
        got = _highs(self, B, coef, facts)
        if got is not None:
            return got
        return self._lp_python(B, coef, facts)

    def _lp_python(self, B, coef, facts):
        nv = len(self.keys)
        lows = [B[k][0] for k in self.keys]
        rows, rhs, slack = [], [], []
        for _kd, _ell, _j, eq, (f, k) in facts:
            row = [0.0] * nv
            shift = float(k)
            for key, v in f.items():
                row[self.col[key]] += float(v)
                shift += float(v) * float(lows[self.col[key]])
            rows.append(row)
            rhs.append(-shift)
            slack.append(not eq)
        n_s = sum(slack)
        M, r = [], []
        s_i = 0
        for row, rh, sl in zip(rows, rhs, slack):
            ext = [0.0] * (n_s + nv)
            if sl:
                ext[s_i] = -1.0
                s_i += 1
            M.append(row + ext)
            r.append(rh)
        for i, k in enumerate(self.keys):          # w_i + t_i = upper - lower
            row = [0.0] * (nv + n_s + nv)
            row[i] = 1.0
            row[nv + n_s + i] = 1.0
            M.append(row)
            r.append(float(B[k][1] - B[k][0]))
        cvec = [0.0] * (nv + n_s + nv)
        for key, v in coef.items():
            cvec[self.col[key]] = -float(v)
        status, x, y = _simplex_max(M, r, cvec)
        nf = len(facts)
        if status == "optimal":
            cands = [[-v for v in y[:nf]]]
            vals = {k: float(lows[i]) + x[i] for i, k in enumerate(self.keys)}
        else:
            cands = [[-v * K for v in y[:nf]] for K in _FARKAS_SCALES]
            vals = None
        return status, facts, cands, vals

    @staticmethod
    def _exact(facts, cand):
        mult = [Fraction(v).limit_denominator(10 ** 12) for v in cand]
        return [max(m, Fraction(0)) if not f[3] else m for m, f in zip(mult, facts)]

    @staticmethod
    def _entries(facts, mult):
        return [[f[0], f[1], f[2], m] for f, m in zip(facts, mult) if m != 0]

    def prove(self, B, form):
        """Multipliers proving ``form ≥ 0`` at ``B``, or ``(None, values at the optimum)``."""
        status, facts, cands, vals = self.lp(B, form[0])
        for cand in cands:
            mult = self._exact(facts, cand)
            if self.low(B, form, facts, mult) >= 0:
                return self._entries(facts, mult), None
        return None, vals

    def lemma(self, B, k, upper, gain=Fraction(1, 1000)):
        """A bound on ``V k`` with its multipliers, or None when it does not improve ``B``."""
        coef = {k: Fraction(-1 if upper else 1)}
        status, facts, cands, _ = self.lp(B, coef)
        if status != "optimal":
            return None
        mult = self._exact(facts, cands[0])
        L = self.low(B, (coef, Fraction(0)), facts, mult)
        l, u = B[k]
        if upper:
            v = _ceil_grid(-L)
            ok = v < u - (u - l) * gain
        else:
            v = _floor_grid(L)
            ok = v > l + (u - l) * gain
        return (v, self._entries(facts, mult)) if ok else None

    def tighten_inputs(self, B, nodes, gain=Fraction(1, 1000)):
        """Lemmas on the inputs, from the input constraints, then on the neurons of the first
        layer, so that the intervals reflect the polytope and not only the box."""
        n = len(self.lo)
        for k, var in [((0, i), "x") for i in range(n)] + [
                ((1, j), "z") for j in range(len(self.net[0][1]))]:
            for upper in (True, False):
                l, u = B[k]
                if l >= u:
                    break
                got = self.lemma(B, k, upper, gain)
                if got is None:
                    continue
                v, entries = got
                node = {"lemma": [0, k[1]], ("atMost" if upper else "atLeast"): _rat(v),
                        "proof": [{"fact": e[:3], "m": _rat(e[3])} for e in entries]}
                if var == "x":
                    node["var"] = "x"
                nodes.append(node)
                B = self.narrow(B, k, (l, v) if upper else (v, u))
        return B

    def tighten(self, B, nodes, first=0, gain=Fraction(1, 1000)):
        """Lemmas on the unstable neurons of layers ``first`` and after, layer by layer, when they
        narrow an interval by at least ``gain`` of its width; returns the narrowed table."""
        for ell in range(first, self.nL - 1):
            for j in range(len(self.net[ell][1])):
                k = (2 * ell + 1, j)
                for upper in (True, False):
                    l, u = B[k]
                    if not (l < 0 < u):
                        break
                    got = self.lemma(B, k, upper, gain)
                    if got is None:
                        continue
                    v, entries = got
                    nodes.append({"lemma": [ell, j], ("atMost" if upper else "atLeast"): _rat(v),
                                  "proof": [{"fact": e[:3], "m": _rat(e[3])} for e in entries]})
                    B = self.narrow(B, k, (l, v) if upper else (v, u))
        return B

    def choose(self, B, vals):
        """The unstable neuron whose ReLU the relaxation violates most."""
        best, pick = -1.0, None
        for ell, j in self.unstable(B):
            gap = 0.0 if vals is None else (vals[(2 * ell + 2, j)]
                                             - max(0.0, vals[(2 * ell + 1, j)]))
            if gap > best:
                best, pick = gap, (ell, j)
        return pick


def _guide_cut(regions, B):
    """The split that a covering by ``regions`` suggests at the intervals ``B``: ``(variable,
    value, regions below, regions above)``, or None when it suggests none (a region holds all of
    ``B``, or none meets it).

    A region maps variables to intervals. When the regions are the leaves of a tree of splits, the
    split at its root crosses none of them; so the cut taken is the one that crosses the fewest,
    and among those the one that divides them most evenly."""
    live = []
    for r in regions:
        cut = {}
        for k, (lo, hi) in r.items():
            l, u = B[k]
            if (hi is not None and hi <= l < u) or (lo is not None and lo >= u > l):
                break                       # the region does not meet these intervals
            lo = None if lo is None or lo <= l else lo
            hi = None if hi is None or hi >= u else hi
            if lo is not None or hi is not None:
                cut[k] = (lo, hi)
        else:
            if not cut:
                return None
            live.append((r, cut))
    ends: dict = {}
    for _, cut in live:
        for k, (lo, hi) in cut.items():
            los, his = ends.setdefault(k, ([], []))
            if lo is not None:
                los.append(lo)
            if hi is not None:
                his.append(hi)
    best = None
    for k, (los, his) in ends.items():
        los.sort()
        his.sort()
        for v in sorted({*los, *his}):
            above = len(los) - bisect.bisect_left(los, v)
            below = bisect.bisect_right(his, v)
            score = (len(live) - above - below, abs(above - below))
            if best is None or score < best[0]:
                best = (score, k, v)
    if best is None:
        return None
    _, k, v = best
    return (k, v,
            [r for r, cut in live if k not in cut or cut[k][0] is None or cut[k][0] < v],
            [r for r, cut in live if k not in cut or cut[k][1] is None or cut[k][1] > v])


def _relu_nodes(net, lo, hi, cls, cons, anys, *, lemmas="none", max_leaves=4096, regions=None,
                search="auto", cache=None) -> list[dict]:
    """The nodes of a ``relu-proof`` tree, from exact arguments (``relu_proof_certificate`` says
    what they mean). ``cache``, a dictionary, keeps what depends on the network and the box only,
    for further calls."""
    if lemmas not in ("root", "all", "none"):
        raise ValueError('lemmas: "root", "all" or "none"')
    if search not in ("auto", "bounds", "lp"):
        raise ValueError('search: "auto", "bounds" or "lp"')
    S = _ReluSearch(net, lo, hi, cls, cons, anys)
    guide = []
    for i, r in enumerate(regions or []):
        g = {}
        for k, ends in r.items():
            g[k] = tuple(None if e is None else _exact(e) for e in ends)
            hidden = k[0] % 2 == 1 and k[0] // 2 + 1 < len(net)
            if k not in S.B0 or not (k[0] == 0 or hidden):
                raise ValueError(f"regions[{i}]: {k} is not an input or a hidden neuron")
            if hidden and any(e not in (None, 0) for e in g[k]):
                raise ValueError(f"regions[{i}]: a neuron is split at 0 only")
        guide.append(g)
    nodes: list[dict] = []
    count = [0]

    def counterexample(vals, i):
        x = [Fraction(vals[(0, j)]).limit_denominator(10 ** 9) for j in range(len(lo))]
        x = [min(max(a, l), u) for a, l, u in zip(x, lo, hi)]
        if not S.inside(x):
            return
        if anys:
            if S.broken(x):
                raise ReluCounterexample(x, "no claim of any_of holds for the input "
                                            f"{[float(a) for a in x]}")
            return
        c, d = cls[i]
        y = relu_eval(net, x)
        val = sum((ci * yi for ci, yi in zip(c, y)), Fraction(0))
        if val > d:
            raise ReluCounterexample(
                x, f"the claim is false: the input {[float(a) for a in x]} "
                   f"gives objective · output = {float(val)} > {float(d)}"
                   + (f" (claim {i})" if len(cls) > 1 else ""))

    def branch(B, k, v, guide=(None, None)):
        l, u = B[k]
        if k[0] % 2 == 1:
            nodes.append({"split": [k[0] // 2, k[1]]})
        else:
            nodes.append({"split": [0, k[1]], "var": "x", "value": _rat(v)})
        grow(S.narrow(B, k, (l, v)), False, guide[0])
        grow(S.narrow(B, k, (v, u)), False, guide[1])

    def grow(B, root, guide):
        if root and cons:
            B = S.tighten_inputs(B, nodes)
        if lemmas == "all" or (lemmas == "root" and root):
            B = S.tighten(B, nodes)
        proofs, vals, bad = [], None, 0
        if anys:
            entries, vals = S.exclude(B)
            if entries is not None:
                proofs.append([{"fact": e[:3], "m": _rat(e[3])} for e in entries])
            elif vals is not None:
                counterexample(vals, 0)     # a quick test, before splitting further
        for i in range(len(cls)):
            entries, vals = S.prove(B, S.target(i))
            if entries is None:
                bad = i
                break
            proofs.append([{"fact": e[:3], "m": _rat(e[3])} for e in entries])
        wanted = 1 if anys else len(cls)
        if len(proofs) == wanted:
            count[0] += 1
            if count[0] > max_leaves:
                raise ValueError(f"more than {max_leaves} leaves needed")
            nodes.append({"leaf": proofs[0]} if wanted == 1 else {"leaves": proofs})
            return
        cut = _guide_cut(guide, B) if guide else None
        if cut is not None:
            branch(B, cut[0], cut[1], cut[2:])
            return
        pick = S.choose(B, vals)
        if pick is not None:
            branch(B, (2 * pick[0] + 1, pick[1]), Fraction(0))
            return
        if vals is not None:
            counterexample(vals, bad)
        i = max(range(len(lo)), key=lambda i: B[(0, i)][1] - B[(0, i)][0])
        l, u = B[(0, i)]
        if u - l < (hi[i] - lo[i]) / 2 ** 20:
            raise ValueError("no proof found (numerical trouble in the search)")
        branch(B, (0, i), (l + u) / 2)

    def test(x):
        counterexample({(0, j): float(a) for j, a in enumerate(x)}, 0)
        for i in range(1, len(cls)):
            counterexample({(0, j): float(a) for j, a in enumerate(x)}, i)

    by_lp = bool(cons or lemmas != "none")
    if search == "bounds" and (by_lp or guide):
        raise ValueError('search="bounds" takes no input_constraints, regions or lemmas')
    got = None
    if search != "lp" and not by_lp:
        try:
            from ._backward import search as backward
        except ImportError:                     # no numpy
            if search == "bounds":
                raise
        else:
            got = backward(net, lo, hi, cls, anys, max_leaves, test, cache)
    if got is not None:
        nodes = got
    elif search == "bounds":
        raise ValueError("no proof found by backward bounds: the claim may hold by almost nothing")
    else:
        grow(S.B0, True, guide)
    return nodes


def relu_proof_certificate(*, layers: Layers, input_low: Sequence, input_high: Sequence,
                           objective: Sequence | None = None, bound=None,
                           claims: Sequence | None = None, any_of: Sequence | None = None,
                           input_constraints: Sequence | None = None, lemmas: str = "none",
                           max_leaves: int = 4096, name: str | None = None,
                           regions: Sequence[Mapping] | None = None,
                           search: str = "auto") -> dict:
    """A ``relu-proof`` certificate: every input in the box ``[input_low, input_high]`` gives an
    output ``y`` with ``objective · y ≤ bound``.

    ``claims``, a list of pairs ``(objective, bound)``, adds claims that must all hold (after
    ``objective`` and ``bound`` if given); a leaf then proves each of them. ``any_of``, a list of
    dictionaries ``{"objective": c, "inputs": a, "bound": d, "strict": False}`` (``objective`` or
    ``inputs`` may be left out), replaces all these claims: every input then meets **at least one**
    of ``a · x + c · y ≤ d`` (``<`` when strict), which one depending on the input. The proof
    supposes that an input breaks all of them and finds a contradiction. ``input_constraints``,
    a list of pairs ``(a, b)``, restricts the inputs to those of the box with ``a · x ≤ b`` for
    each (a polytope cut by the box); the producer then first proves, as lemmas, the bounds that
    the constraints give to the inputs and to the neurons of the first layer.

    The proof is found by a search over case splits, as complete verifiers do. ``search`` chooses
    how a case is closed:

    - ``"bounds"`` (needs numpy): by linear bounds propagated back through the layers, first for the
      ranges of the neurons, then for the claim. The certificate holds the splits and some slopes;
      the checker recomputes the bounds. This is by far the faster way, in search and in size.
    - ``"lp"``: by a linear program at each node, whose dual values the certificate holds. It can
      prove a claim that holds with equality, and takes ``input_constraints``, ``lemmas`` and
      ``regions``.
    - ``"auto"`` (the default): ``"bounds"`` when it applies, then ``"lp"`` if it does not succeed
      (``regions`` then serve the second only).

    What follows is about ``"lp"``. With ``lemmas`` set to
    ``"root"`` or ``"all"`` (default ``"none"``), the bounds of the neurons whose sign is unknown
    are first tightened, at the root or at every node: a linear program over the facts gives each
    bound and its multipliers, written as a lemma. That needs fewer splits but, on the networks
    tried, more time to check, since each leaf already solves the whole linear program; it is
    there to compare. Then a linear program over the facts that hold
    at the node (the affine maps, ``a ≥ z`` and the triangle for the neurons of unknown sign,
    ``a = z`` for the others, the intervals of every variable) is solved in floating point; its
    dual values become the Farkas multipliers of a leaf when the checker's exact computation
    accepts them; otherwise the neuron whose ReLU the solution violates most is split (an input
    is split in two when no neuron is left). Raises ``ReluCounterexample`` (a ``ValueError``)
    when the claim is false and an input that shows it is found, and ``ValueError`` when more than
    ``max_leaves`` leaves would be needed.

    ``regions``, the cases into which another verifier divided the problem, makes the search
    follow its splits. Each region is a dictionary from variables to intervals ``(low, high)``,
    ``None`` for no bound: the variable ``(2ℓ + 1, j)`` is output ``j`` of the affine map of layer
    ``ℓ`` (``(None, 0)`` for an inactive neuron, ``(0, None)`` for an active one; only 0 is a
    bound there) and ``(0, i)`` is input ``i``. They are suggestions: a node that is proved
    earlier is not split, a region that is not proved is split further, and regions that leave a
    part out only make the search find its own way there."""
    if (objective is None) != (bound is None):
        raise ValueError("objective, bound: give both or neither")
    net = _layers(layers)
    lo = [_exact(a) for a in input_low]
    hi = [_exact(a) for a in input_high]
    cls = ([] if objective is None else [(objective, bound)]) + list(claims or [])
    if any_of is not None:
        if cls:
            raise ValueError("any_of replaces objective, bound and claims")
        if not any_of:
            raise ValueError("any_of: at least one claim")
    elif not cls:
        raise ValueError("give objective and bound, claims, or any_of")
    n_out = len(net[-1][1])
    anys = []
    for i, cl in enumerate(any_of or []):
        if not {"bound"} < set(cl) <= {"objective", "inputs", "bound", "strict"} or not (
                {"objective", "inputs"} & set(cl)):
            raise ValueError(f"any_of[{i}]: give bound, with objective, inputs or both "
                             "(and strict if it is)")
        a = [_exact(v) for v in cl.get("inputs", [])]
        c = [_exact(v) for v in cl.get("objective", [])]
        if ("inputs" in cl and len(a) != len(lo)) or ("objective" in cl and len(c) != n_out):
            raise ValueError(f"any_of[{i}]: {len(lo)} weights of inputs and {n_out} of outputs "
                             "are expected")
        anys.append((a, c, _exact(cl["bound"]), bool(cl.get("strict", False))))
    cls = [([_exact(a) for a in c], _exact(d)) for c, d in cls]
    cons = [([_exact(a) for a in row], _exact(b)) for row, b in (input_constraints or [])]
    nodes = _relu_nodes(net, lo, hi, cls, cons, anys, lemmas=lemmas, max_leaves=max_leaves,
                        regions=regions, search=search)
    cert: dict = {"kind": "relu-proof",
                  "layers": [{"weights": [[_rat(_exact(w)) for w in row] for row in W],
                              "bias": [_rat(_exact(b)) for b in bias]} for W, bias in layers],
                  "inputLow": [_rat(a) for a in lo], "inputHigh": [_rat(a) for a in hi]}
    if objective is not None:
        cert["objective"] = [_rat(a) for a in cls[0][0]]
        cert["bound"] = _rat(cls[0][1])
    if len(cls) > (objective is not None):
        cert["claims"] = [{"objective": [_rat(a) for a in c], "bound": _rat(d)}
                          for c, d in cls[(objective is not None):]]
    if anys:
        cert["anyOf"] = []
        for cl, (a, c, d, strict) in zip(any_of, anys):
            o = {"objective": [_rat(v) for v in c]} if "objective" in cl else {}
            if "inputs" in cl:
                o["inputs"] = [_rat(v) for v in a]
            o["bound"] = _rat(d)
            if strict:
                o["strict"] = True
            cert["anyOf"].append(o)
    if cons:
        cert["inputConstraints"] = [{"a": [_rat(a) for a in row], "b": _rat(b)}
                                    for row, b in cons]
    cert["nodes"] = nodes
    if name is not None:
        cert["name"] = name
    return cert
