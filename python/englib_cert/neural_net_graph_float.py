"""Producers of ``net-graph-float-bounds`` certificates: bounds on the outputs of a network graph
(the nodes of ``net-graph-bounds``) run in a binary floating-point format, with the precisions of
``relu-float-bounds`` (``fmt`` for the sums, ``products``, ``output``, ``subnormals``).

``graph_float_bounds`` computes what the checker computes (``Englib.NeuralNet.gBoundsF``): the
boxes of ``net-graph-bounds`` widened by the rounding error of each operation. The sigmoid, tanh
and softmax are refused, as by the checker: their value in floating point depends on a library's
exponential, whose accuracy is not proved.

``graph_float_eval`` runs the graph in a binary format with rounding to nearest, ties to even,
the sums from left to right: one of the runs the certificate covers, to test the producer (not a
proof).
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from .neural_net import (FORMATS, _cells, _down, _exact, _expand, _fmt, _leaky_hi, _leaky_lo,
                         _up, net_graph_bounds_certificate)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "graph_float_bounds",
    "graph_float_eval",
    "net_graph_float_bounds_certificate",
]

#: The operations refused in floating point.
_NO_FLOAT_MODEL = ("sigmoid", "tanh", "softmax")


def _precisions(fmt, products, output, subnormals):
    if subnormals not in ("keep", "flush"):
        raise ValueError(f"subnormals {subnormals!r}: use keep or flush")
    fl = subnormals == "flush"
    acc = _fmt(fmt, fl)
    prod = acc if products is None else (None if products == "exact" else _fmt(products, fl))
    out = None if output is None else _fmt(output, fl)
    return prod, acc, out


def _row(prod, acc, out, row, bi, lo, hi):
    """``rowOk`` and ``rowLo``, ``rowHi`` of ``Englib.NeuralNet`` for a sparse row; ``None`` if
    a value may overflow or the row is too long for the precision of its sums."""
    au, ae, amax = acc
    n = len(row)
    A = sum((max(abs(w * lo[j]), abs(w * hi[j])) for j, w in row), Fraction(0)) + abs(bi)
    pu, pe, pmax = prod if prod is not None else (Fraction(0), Fraction(0), A)
    if not n * au < 1 or A > pmax:
        return None
    P = _up(1 / (1 - n * au))
    A1 = (1 + pu) * A + n * pe
    if P * (A1 + n * ae) > amax:
        return None
    e1 = (P - 1) * A1 + n * P * ae + pu * A + n * pe
    ou, oe, omax = out if out is not None else (Fraction(0), Fraction(0), A + e1)
    if A + e1 > omax:
        return None
    err = e1 + ou * (A + e1) + oe
    dlo = sum((w * (lo[j] if w >= 0 else hi[j]) for j, w in row), Fraction(0))
    dhi = sum((w * (hi[j] if w >= 0 else lo[j]) for j, w in row), Fraction(0))
    return _down(dlo + bi - err), _up(dhi + bi + err)


def _add_err(acc, out, M):
    """``addErr`` of ``Englib.NeuralNet`` (rounded in ``acc``, then in ``out``), ``None`` where
    ``addOk`` fails (a rounding may overflow)."""
    au, ae, amax = acc
    e1 = au * M + ae
    ou, oe, omax = out if out is not None else (Fraction(0), Fraction(0), M + e1)
    if M > amax or M + e1 > omax:
        return None
    return e1 + ou * (M + e1) + oe


def _add(acc, out, lo, hi):
    """``addOk``, ``addLo`` and ``addHi`` of ``Englib.NeuralNet``."""
    err = _add_err(acc, out, max(abs(lo), abs(hi)))
    if err is None:
        return None
    return _down(lo - err), _up(hi + err)


def _leaky_f(acc, out, a, lo, hi):
    """``leakyOkF``, ``leakyLoF`` and ``leakyHiF`` of ``Englib.NeuralNet``: the product rounded
    as an entry of a sum."""
    p, q = _leaky_lo(a, lo, hi), _leaky_hi(a, lo, hi)
    if a in (0, 1):
        return p, q
    err = _add_err(acc, out, abs(a * lo))
    if err is None:
        return None
    if lo >= 0:
        err = Fraction(0)
    return _down(p - err), _up(q + err)


def _graph_box_float(ops, lo, hi, prec):
    """``gBoundsF`` on one cell: the box of the output, or a message saying which node fails."""
    prod, acc, out = prec
    vals = [(lo, hi)]
    for k, op in enumerate(ops):
        kind, src = op[0], op[1]
        if kind in _NO_FLOAT_MODEL:
            raise ValueError(f"nodes[{k}].op: {kind!r} has no floating-point model (refused)")
        bl, bu = vals[src] if kind != "add" else ([], [])
        if kind == "affine":
            rs = [_row(prod, acc, out, row, b, bl, bu) for row, b in zip(op[2], op[3])]
            if any(r is None for r in rs):
                return f"nodes[{k}]: a value may overflow, or a row is too long"
            box = ([r[0] for r in rs], [r[1] for r in rs])
        elif kind == "relu":
            box = ([max(Fraction(0), a) for a in bl], [max(Fraction(0), a) for a in bu])
        elif kind == "leaky":
            rs = [_leaky_f(acc, out, op[2], a, b) for a, b in zip(bl, bu)]
            if any(r is None for r in rs):
                return f"nodes[{k}]: a product slope * x may overflow"
            box = ([r[0] for r in rs], [r[1] for r in rs])
        elif kind == "add":
            (la, ua), (lb, ub) = vals[op[1]], vals[op[2]]
            rs = [_add(acc, out, p + q, s + t) for p, q, s, t in zip(la, lb, ua, ub)]
            if any(r is None for r in rs):
                return f"nodes[{k}]: a sum may overflow"
            box = ([r[0] for r in rs], [r[1] for r in rs])
        else:
            box = ([max(bl[j] for j in g) for g in op[2]],
                   [max(bu[j] for j in g) for g in op[2]])
        vals.append(box)
    return vals[-1]


def graph_float_bounds(nodes: Sequence[dict], input_low: Sequence, input_high: Sequence,
                       splits: Sequence[int] | None = None, fmt: str = "binary32",
                       products: str | None = None, output: str | None = None,
                       subnormals: str = "keep") -> tuple[list[Fraction], list[Fraction]]:
    """The bounds the ``net-graph-float-bounds`` checker computes for the network graph run in
    the format ``fmt`` (``"binary16"``, ``"binary32"``, ``"binary64"``, ``"bfloat16"``,
    ``"e5m2"`` or ``"e4m3"``): the least lower and greatest upper bound over the cells of the
    split input box. Mixed precision as in ``relu_float_bounds``. Raises ``ValueError`` for a
    sigmoid, tanh or softmax, or where a value may overflow."""
    prec = _precisions(fmt, products, output, subnormals)
    lo = [_exact(a) for a in input_low]
    hi = [_exact(a) for a in input_high]
    ops = _expand(nodes, len(lo))
    ks = list(splits) if splits is not None else [1] * len(lo)
    out_lo: list[Fraction] | None = None
    out_hi: list[Fraction] = []
    for cl, cu in _cells(lo, hi, ks):
        r = _graph_box_float(ops, cl, cu, prec)
        if isinstance(r, str):
            raise ValueError(f"on the cell from {cl} to {cu}, {r}")
        a, b = r
        if out_lo is None:
            out_lo, out_hi = a, b
        else:
            out_lo = [min(p, q) for p, q in zip(out_lo, a)]
            out_hi = [max(p, q) for p, q in zip(out_hi, b)]
    assert out_lo is not None
    return out_lo, out_hi


def _round(x: Fraction, fmt: str) -> Fraction:
    """``x`` rounded to nearest, ties to even, in a binary format (``Float.Binary.roundRaw``);
    ``OverflowError`` above its largest number."""
    p, emax = FORMATS[fmt]
    qmin = 2 - emax - p
    if x == 0:
        return x
    e = abs(x).numerator.bit_length() - abs(x).denominator.bit_length()
    if Fraction(2) ** e > abs(x):
        e -= 1
    q = max(e - p + 1, qmin)
    r = round(x / Fraction(2) ** q) * Fraction(2) ** q
    if abs(r) > (2 - Fraction(2, 2 ** p)) * Fraction(2) ** emax:
        raise OverflowError(f"{float(x)} overflows {fmt}")
    return r


def graph_float_eval(nodes: Sequence[dict], x: Sequence, fmt: str = "binary32",
                     products: str | None = None, output: str | None = None) -> list[Fraction]:
    """The output of the network graph for the input ``x``, run in binary formats (not
    ``"e4m3"``) with rounding to nearest, ties to even: products in ``products`` (default
    ``fmt``; ``"exact"``), sums from left to right in ``fmt``, outputs of affine maps, sums and
    leaky ReLU products rounded in ``fmt`` then in ``output`` if given. One run
    among those a ``net-graph-float-bounds`` certificate covers: a test, not a proof."""
    pf = fmt if products is None else products

    def rp(v):
        return v if pf == "exact" else _round(v, pf)

    def ro(v):
        return v if output is None else _round(v, output)

    ops = _expand(nodes, len(x))
    vals = [[_exact(a) for a in x]]
    for op in ops:
        kind, src = op[0], op[1]
        if kind in _NO_FLOAT_MODEL:
            raise ValueError(f"{kind!r} has no floating-point model")
        v = vals[src]
        if kind == "affine":
            ys = []
            for row, b in zip(op[2], op[3]):
                s = b
                for j, w in row:
                    s = _round(s + rp(w * v[j]), fmt)
                ys.append(ro(s))
        elif kind == "relu":
            ys = [max(Fraction(0), a) for a in v]
        elif kind == "leaky":
            a = op[2]
            ys = [t if t >= 0 else (a * t if a in (0, 1) else ro(_round(a * t, fmt))) for t in v]
        elif kind == "add":
            ys = [ro(_round(p + q, fmt)) for p, q in zip(vals[op[1]], vals[op[2]])]
        else:
            ys = [max(v[j] for j in g) for g in op[2]]
        vals.append(ys)
    return vals[-1]


def net_graph_float_bounds_certificate(*, nodes: Sequence[dict], input_low: Sequence,
                                       input_high: Sequence, fmt: str = "binary32",
                                       splits: Sequence[int] | None = None,
                                       output_low: Sequence | None = None,
                                       output_high: Sequence | None = None,
                                       training: Sequence[Sequence] | None = None,
                                       name: str | None = None, products: str | None = None,
                                       output: str | None = None,
                                       subnormals: str = "keep") -> dict:
    """A ``net-graph-float-bounds`` certificate: bounds on the outputs of a network graph run in
    floating point (``fmt``, ``products``, ``output``, ``subnormals`` as in
    ``graph_float_bounds``). Without claimed bounds, those of ``graph_float_bounds`` are
    claimed."""
    if output_low is None or output_high is None:
        a, b = graph_float_bounds(nodes, input_low, input_high, splits, fmt, products, output,
                                  subnormals)
        output_low = a if output_low is None else output_low
        output_high = b if output_high is None else output_high
    cert = net_graph_bounds_certificate(nodes=nodes, input_low=input_low,
                                        input_high=input_high, splits=splits,
                                        output_low=output_low, output_high=output_high,
                                        training=training, name=name)
    extra = {k: v for k, v in (("products", products), ("output", output),
                               ("subnormals", "flush" if subnormals == "flush" else None))
             if v is not None}
    return {"kind": "net-graph-float-bounds", "format": fmt, **extra,
            **{k: v for k, v in cert.items() if k != "kind"}}
