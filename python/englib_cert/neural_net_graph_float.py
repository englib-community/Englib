"""Producers of ``net-graph-float-bounds`` certificates: bounds on the outputs of a network graph
(the nodes of ``net-graph-bounds``) run in a binary floating-point format, with the precisions of
``relu-float-bounds`` (``fmt`` for the sums, ``products``, ``output``, ``subnormals``).

``graph_float_bounds`` computes what the checker computes (``Englib.NeuralNet.gBoundsF``): the
boxes of ``net-graph-bounds`` widened by the rounding error of each operation. The sigmoid, tanh,
softmax, exponential, sine and cosine depend on a library whose accuracy is not proved: they are
refused, as by the checker, unless ``library`` declares that accuracy (``{"exp": c, "sigmoid": c,
"tanh": c, "sin": c, "cos": c, "subtractMax": True}``, each ``c`` a number of unit roundoffs of
``fmt``: 1 for a correctly rounded function, ``2 k`` for one documented within ``k`` ulps). The
bounds then hold **if the library meets the declared accuracy**, an assumption the checker cannot
verify.

``graph_float_eval`` runs the graph in a binary format with rounding to nearest, ties to even,
the sums from left to right, the elementary functions from Python's ``math`` (binary64) rounded
to the format: one of the runs the certificate covers, to test the producer (not a proof).
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence

from ._graph_functions import FUNCTIONS, bounds, value
from .neural_net import (FORMATS, _cells, _down, _exact, _exp_dn, _exp_up, _expand, _fmt, _imul,
                         _leaky_hi, _leaky_lo, _lit, _rows, _sig_hi, _sig_lo, _up,
                         net_graph_bounds_certificate)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "graph_float_bounds",
    "graph_float_eval",
    "net_graph_float_bounds_certificate",
]

#: The operations refused in floating point unless the library's accuracy is declared.
_NO_FLOAT_MODEL = ("sigmoid", "tanh", "softmax", "exp", "sin", "cos")


def _library(library):
    """``(exp, sigmoid, tanh, shift, sin, cos)`` of a ``library`` dictionary (``NeuralNet.Lib``)."""
    lib = dict(library or {})
    unknown = set(lib) - {"exp", "sigmoid", "tanh", "subtractMax", "sin", "cos"}
    if unknown:
        raise ValueError(f"library: unknown keys {sorted(unknown)}")
    acc = []
    for k in ("exp", "sigmoid", "tanh", "sin", "cos"):
        v = lib.get(k)
        if v is not None:
            v = _exact(v)
            if v <= 0:
                raise ValueError(f"library.{k}: {v} is not above 0")
        acc.append(v)
    shift = lib.get("subtractMax", True)
    if not isinstance(shift, bool):
        raise ValueError(f"library.subtractMax: {shift!r} is not a bool")
    return acc[0], acc[1], acc[2], shift, acc[3], acc[4]


def _accuracies(lib):
    """The library by name, as ``_graph_backward`` reads it (``None``: ``subtractMax``)."""
    return dict(zip(("exp", "sigmoid", "tanh", None, "sin", "cos"), lib))


def _has(lib, kind):
    """Whether the library declares what ``kind`` needs (``Cert.libHas``)."""
    e, sg, th, _, sn, cs = lib
    return {"sigmoid": sg is not None or e is not None, "tanh": th is not None,
            "softmax": e is not None, "exp": e is not None, "sin": sn is not None,
            "cos": cs is not None}.get(kind, True)


def _amax(p, q):
    return max(abs(p), abs(q))


def _rnd(acc, lo, hi):
    """``rndOk``, ``rndLo``, ``rndHi``: one rounding in ``acc``."""
    u, eta, big = acc
    M = _amax(lo, hi)
    if M > big:
        return None
    err = u * M + eta
    return _down(lo - err), _up(hi + err)


def _out_err(out, M):
    """``outErr`` (``None`` where ``outOk`` fails)."""
    ou, oe, omax = out if out is not None else (Fraction(0), Fraction(0), M)
    return None if M > omax else ou * M + oe


def _lib(acc, out, c, a, b):
    """``libOk``, ``libLo``, ``libHi``: a library function of declared accuracy ``c``, its
    exact value in ``[a, b]``."""
    u, eta, _ = acc
    E = c * (u * _amax(a, b) + eta)
    oe = _out_err(out, _amax(a - E, b + E))
    if oe is None:
        return None
    return _down(a - E - oe), _up(b + E + oe)


def _exp_lo_f(acc, c, lo):
    """``expLoF``."""
    u, eta, _ = acc
    return max(Fraction(0), _down(_exp_dn(lo) * (1 - c * u) - c * eta))


def _exp_hi_f(acc, c, hi):
    """``expHiF``."""
    u, eta, _ = acc
    return _up(_exp_up(hi) * (1 + c * u) + c * eta)


def _exp_ok(acc, c, hi):
    """``expOkF``."""
    u, _, big = acc
    return c * u <= 1 and _exp_up(hi) <= big


def _exp_f(acc, out, c, lo, hi):
    """``expOkO``, ``expLoO``, ``expHiO``."""
    if not _exp_ok(acc, c, hi):
        return None
    e = c * (acc[0] * _exp_up(hi) + acc[1])
    top = _exp_up(hi) + e
    oe = _out_err(out, top)
    if oe is None:
        return None
    return _down(max(Fraction(0), _exp_dn(lo) - e) - oe), _up(top + oe)


def _sigmoid_f(acc, out, lib, lo, hi):
    """``sigOkL``, ``sigLoL``, ``sigHiL``."""
    e, sg = lib[:2]
    if sg is not None:
        return _lib(acc, out, sg, _sig_lo(lo), _sig_hi(hi))
    if not _exp_ok(acc, e, -lo):
        return None
    s = _rnd(acc, 1 + _exp_lo_f(acc, e, -hi), 1 + _exp_hi_f(acc, e, -lo))
    if s is None or s[0] <= 0:
        return None
    return _add(acc, out, 1 / s[1], 1 / s[0])


def _div0(a, b):
    """``a / b``, 0 if ``b = 0`` (as in Lean)."""
    return a / b if b != 0 else Fraction(0)


def _softmax_f(acc, out, lib, lo, hi):
    """``softOkF`` and ``softBoxF``: the box, or ``None``."""
    c, shift = lib[0], lib[3]
    uu, eta, big = acc
    if shift:
        Mu, Ml = max(hi), max(lo)
        z = [_rnd(acc, a - Mu, min(Fraction(0), b - Ml)) for a, b in zip(lo, hi)]
        if any(r is None for r in z):
            return None
    else:
        z = list(zip(lo, hi))
    if not all(_exp_ok(acc, c, b) for _, b in z):
        return None
    ea = [_exp_lo_f(acc, c, a) for a, _ in z]
    eb = [_exp_hi_f(acc, c, b) for _, b in z]
    A, B, n = sum(ea, Fraction(0)), sum(eb, Fraction(0)), len(ea) - 1
    if not n * uu < 1:
        return None
    Pn = _up(1 / (1 - n * uu))
    if Pn * (B + n * eta) > big:
        return None
    ES = (Pn - 1) * B + n * Pn * eta
    A2 = A
    if shift:
        z0 = _rnd(acc, Fraction(0), Fraction(0))
        if z0 is None or not _exp_ok(acc, c, z0[1]):
            return None
        A2 = max(A, _exp_lo_f(acc, c, z0[0]))
    if not 0 < A2 - ES:
        return None
    los, his = [], []
    for a, b in zip(ea, eb):
        if a < 0 or B - b + ES < 0:
            return None
        qlo = _div0(a, a + (B - b + ES))
        D = A - a - ES
        qhi = _div0(b, b + D) if D >= 0 else _div0(b, A2 - ES)
        r = _add(acc, out, qlo, qhi)
        if r is None:
            return None
        los.append(r[0])
        his.append(r[1])
    return los, his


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


def _graph_box_float(ops, lo, hi, prec, lib=(None, None, None, True, None, None), whole=False):
    """``gBoundsF`` on one cell: the box of the output (of every node if ``whole``), or a message
    saying which node fails."""
    prod, acc, out = prec
    vals = [(lo, hi)]
    for k, op in enumerate(ops):
        kind, src = op[0], op[1]
        if kind in _NO_FLOAT_MODEL and not _has(lib, kind):
            raise ValueError(f"nodes[{k}].op: {kind!r} has no floating-point model (refused) "
                             "unless library declares the accuracy it needs")
        bl, bu = vals[src] if kind not in ("add", "mul") else ([], [])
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
        elif kind in ("sigmoid", "tanh"):
            if kind == "sigmoid":
                rs = [_sigmoid_f(acc, out, lib, a, b) for a, b in zip(bl, bu)]
            else:
                rs = [_lib(acc, out, lib[2], 2 * _sig_lo(2 * a) - 1, 2 * _sig_hi(2 * b) - 1)
                      for a, b in zip(bl, bu)]
            if any(r is None for r in rs):
                return f"nodes[{k}]: a {kind} may overflow or is not bounded"
            box = ([r[0] for r in rs], [r[1] for r in rs])
        elif kind == "softmax":
            rs = [_softmax_f(acc, out, lib, a, b) for a, b in zip(_rows(op, bl), _rows(op, bu))]
            if any(r is None for r in rs):
                return (f"nodes[{k}]: an exponential or the sum may overflow, or the sum may "
                        "come near 0")
            box = ([y for r in rs for y in r[0]], [y for r in rs for y in r[1]])
        elif kind == "exp":
            rs = [_exp_f(acc, out, lib[0], a, b) for a, b in zip(bl, bu)]
            if any(r is None for r in rs):
                return f"nodes[{k}]: an exponential may overflow"
            box = ([r[0] for r in rs], [r[1] for r in rs])
        elif kind in ("sin", "cos"):
            rs = [_lib(acc, out, lib[4 if kind == "sin" else 5],
                       *bounds(kind, a, b, _exp_dn, _exp_up)) for a, b in zip(bl, bu)]
            if any(r is None for r in rs):
                return f"nodes[{k}]: a {kind} is not bounded"
            box = ([r[0] for r in rs], [r[1] for r in rs])
        elif kind in ("mul", "square", "recip"):
            if kind == "mul":
                (la, ua), (lb, ub) = vals[op[1]], vals[op[2]]
                ex = [_imul(*t) for t in zip(la, ua, lb, ub)]
            else:
                ex = [bounds(kind, a, b, _exp_dn, _exp_up) for a, b in zip(bl, bu)]
            rs = [_add(acc, out, p, q) for p, q in ex]
            if any(r is None for r in rs):
                return f"nodes[{k}]: a product may overflow"
            box = ([r[0] for r in rs], [r[1] for r in rs])
        else:
            box = ([max(bl[j] for j in g) for g in op[2]],
                   [max(bu[j] for j in g) for g in op[2]])
        vals.append(box)
    return vals if whole else vals[-1]


def graph_float_bounds(nodes: Sequence[dict], input_low: Sequence, input_high: Sequence,
                       splits: Sequence[int] | None = None, fmt: str = "binary32",
                       products: str | None = None, output: str | None = None,
                       subnormals: str = "keep", library: dict | None = None
                       ) -> tuple[list[Fraction], list[Fraction]]:
    """The bounds the ``net-graph-float-bounds`` checker computes for the network graph run in
    the format ``fmt`` (``"binary16"``, ``"binary32"``, ``"binary64"``, ``"bfloat16"``,
    ``"e5m2"`` or ``"e4m3"``): the least lower and greatest upper bound over the cells of the
    split input box. Mixed precision as in ``relu_float_bounds``. ``library``: the declared
    accuracy of the library (an assumption), needed for a sigmoid, tanh or softmax. Raises
    ``ValueError`` for a sigmoid, tanh or softmax the library does not cover, or where a value
    may overflow."""
    prec = _precisions(fmt, products, output, subnormals)
    lib = _library(library)
    lo = [_exact(a) for a in input_low]
    hi = [_exact(a) for a in input_high]
    ops = _expand(nodes, len(lo))
    ks = list(splits) if splits is not None else [1] * len(lo)
    out_lo: list[Fraction] | None = None
    out_hi: list[Fraction] = []
    for cl, cu in _cells(lo, hi, ks):
        r = _graph_box_float(ops, cl, cu, prec, lib)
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
                     products: str | None = None, output: str | None = None,
                     library: dict | None = None) -> list[Fraction]:
    """The output of the network graph for the input ``x``, run in binary formats (not
    ``"e4m3"``) with rounding to nearest, ties to even: products in ``products`` (default
    ``fmt``; ``"exact"``), sums from left to right in ``fmt``, outputs of affine maps, sums and
    leaky ReLU products rounded in ``fmt`` then in ``output`` if given. The sigmoid, tanh and
    softmax as the model of ``library`` says, their elementary functions from Python's ``math``
    (binary64) rounded to ``fmt``, which meets an accuracy of about 1 unit roundoff of a
    narrower format. One run among those a ``net-graph-float-bounds`` certificate covers: a
    test, not a proof."""
    pf = fmt if products is None else products
    lib = _library(library)

    def rf(v):
        return _round(v, fmt)

    def mexp(v):
        return rf(Fraction(math.exp(float(v))))

    def rp(v):
        return v if pf == "exact" else _round(v, pf)

    def ro(v):
        return v if output is None else _round(v, output)

    ops = _expand(nodes, len(x))
    vals = [[_exact(a) for a in x]]
    for op in ops:
        kind, src = op[0], op[1]
        if kind in _NO_FLOAT_MODEL and not _has(lib, kind):
            raise ValueError(f"{kind!r} has no floating-point model without its library")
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
        elif kind == "sigmoid" and lib[1] is not None:
            ys = [ro(rf(Fraction(1 / (1 + math.exp(-float(a)))))) for a in v]
        elif kind == "sigmoid":
            ys = [ro(rf(1 / rf(1 + mexp(-a)))) for a in v]
        elif kind == "tanh":
            ys = [ro(rf(Fraction(math.tanh(float(a))))) for a in v]
        elif kind == "softmax":
            ys = []
            for r in _rows(op, v):
                m = max(r)
                es = [mexp(rf(a - m) if lib[3] else a) for a in r]
                S = es[0]
                for t in es[1:]:
                    S = rf(S + t)
                ys += [ro(rf(t / S)) for t in es]
        elif kind == "mul":
            ys = [ro(rf(p * q)) for p, q in zip(vals[op[1]], vals[op[2]])]
        elif kind in FUNCTIONS.values():
            ys = [ro(rf(value(kind, a))) for a in v]
        else:
            ys = [max(v[j] for j in g) for g in op[2]]
        vals.append(ys)
    return vals[-1]


def _run_fields(fmt, products, output, subnormals, library):
    """The fields of a certificate that say how a network runs in floating point."""
    lib = None
    if library is not None:
        _library(library)
        lib = {k: (v if isinstance(v, bool) else _lit(_exact(v)))
               for k, v in library.items() if v is not None}
    extra = {k: v for k, v in (("products", products), ("output", output),
                               ("subnormals", "flush" if subnormals == "flush" else None),
                               ("library", lib))
             if v is not None}
    return {"format": fmt, **extra}


def net_graph_float_bounds_certificate(*, nodes: Sequence[dict], input_low: Sequence,
                                       input_high: Sequence, fmt: str = "binary32",
                                       splits: Sequence[int] | None = None,
                                       output_low: Sequence | None = None,
                                       output_high: Sequence | None = None,
                                       training: Sequence[Sequence] | None = None,
                                       name: str | None = None, products: str | None = None,
                                       output: str | None = None,
                                       subnormals: str = "keep",
                                       library: dict | None = None) -> dict:
    """A ``net-graph-float-bounds`` certificate: bounds on the outputs of a network graph run in
    floating point (``fmt``, ``products``, ``output``, ``subnormals``, ``library`` as in
    ``graph_float_bounds``). Without claimed bounds, those of ``graph_float_bounds`` are
    claimed. With ``library``, the claim holds only if the library meets the declared
    accuracy, which the checker cannot verify."""
    if output_low is None or output_high is None:
        a, b = graph_float_bounds(nodes, input_low, input_high, splits, fmt, products, output,
                                  subnormals, library)
        output_low = a if output_low is None else output_low
        output_high = b if output_high is None else output_high
    cert = net_graph_bounds_certificate(nodes=nodes, input_low=input_low,
                                        input_high=input_high, splits=splits,
                                        output_low=output_low, output_high=output_high,
                                        training=training, name=name)
    return {"kind": "net-graph-float-bounds",
            **_run_fields(fmt, products, output, subnormals, library),
            **{k: v for k, v in cert.items() if k != "kind"}}
