"""Producer of ``quantized-graph-proof`` certificates: linear claims on the integer outputs of a
network that runs in 8-bit integers (convolutions, residual additions, pooling, clamps), with the
requantisation rule of a named runtime, for every integer input of a box.

Also here: the rules themselves (``requantize``), the exact run of an integer network
(``int_graph_eval``) and a simple quantisation of a small floating-point one (``quantize_graph``).
"""

from __future__ import annotations

import math
import struct
from fractions import Fraction
from typing import Sequence

from ._common import fraction_text

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["IntGraphCounterexample", "fixed_point_multiplier", "int_graph_eval",
           "quantize_graph", "quantized_graph_proof_certificate", "requantize"]

#: The laws in ``binary32``, all those with a real factor, those with a 31-bit multiplier and a shift, and the one with a
#: divisor.
XNNPACK_LAW = "litert-xnnpack-float32-2.18"
FLOAT32_LAWS = ("onnxruntime-float32-1.20", XNNPACK_LAW)
FACTOR_LAWS = ("onnx-qlinear-10", *FLOAT32_LAWS)
FIXED_LAWS = ("litert-double-rounding-2.18", "litert-single-rounding-2.18",
              "cmsis-nn-double-rounding-7.0", "cmsis-nn-single-rounding-7.0")
AVERAGE_LAW = "litert-average-2.18"
#: The left shift of the inputs of an 8-bit addition in LiteRT.
ADD_SHIFT = 20
#: The range of the type of the activations, and the greatest magnitude of a weight.
INT8, WEIGHT_MAX = (-128, 127), 127


class IntGraphCounterexample(ValueError):
    """What ``quantized_graph_proof_certificate`` was asked to prove is false: the integer input
    ``input``, in the box, gives the output ``output``, which breaks it (computed exactly)."""

    def __init__(self, x: Sequence[int], y: Sequence[int], message: str):
        self.input, self.output = list(x), list(y)
        super().__init__(message)


def _float32(x) -> Fraction:
    """A number that ``float`` holds exactly, rounded to ``binary32``."""
    return Fraction(struct.unpack("f", struct.pack("f", float(x)))[0])


def requantize(law: str, x: int, *, multiplier=None, shift: int | None = None,
               divisor: int | None = None) -> int:
    """What the law ``law`` makes of the accumulator ``x``, before the zero point and the clamp:
    ``Requant.Law.run``."""
    if law == "onnx-qlinear-10":
        return round(Fraction(multiplier) * x)
    if law in FLOAT32_LAWS:
        m = Fraction(multiplier)
        if _float32(m) != m:
            raise ValueError("multiplier: a binary32 number expected for this law")
        return round(_float32(_float32(x) * m))
    if law == AVERAGE_LAW:
        n = divisor
        return (x + n // 2) // n if x > 0 else -((-x + n // 2) // n)
    if law not in FIXED_LAWS:
        raise ValueError(f"unknown law {law!r}")
    M, s = int(multiplier), int(shift)
    if "single" in law:
        t = 31 - s
        return (x * M + (1 << (t - 1))) >> t
    high = ((x << max(s, 0)) * M + (1 << 30)) >> 31
    e = max(-s, 0)
    mask = (1 << e) - 1
    return (high >> e) + ((high & mask) > (mask >> 1) + (high < 0))


def fixed_point_multiplier(factor) -> tuple[int, int]:
    """``(M, s)`` with ``M / 2^31 · 2^s`` close to a real ``factor`` above 0 and
    ``2^30 ≤ M < 2^31``: the form that the fixed-point laws take."""
    f = Fraction(factor)
    if f <= 0:
        raise ValueError("factor: above 0 expected")
    s = 0
    while f >= 1:
        f, s = f / 2, s + 1
    while f < Fraction(1, 2):
        f, s = f * 2, s - 1
    M = int(f * 2 ** 31 + Fraction(1, 2))
    return (M // 2, s + 1) if M == 2 ** 31 else (M, s)


# ---------------------------------------------------------------------------------------------
# The operations
# ---------------------------------------------------------------------------------------------

def _windows(o, kh, kw):
    """For a window of ``kh`` by ``kw`` entries on the image of ``o``: the positions of the output,
    each with its list of ``(a, b, row, column)`` inside the image."""
    H, W = o["height"], o["width"]
    sh, sw = o.get("stride", (1, 1))
    pt, pl, pb, pr = o.get("padding", (0, 0, 0, 0))
    out = []
    for r in range((H + pt + pb - kh) // sh + 1):
        for s in range((W + pl + pr - kw) // sw + 1):
            out.append([(a, b, r * sh + a - pt, s * sw + b - pl)
                        for a in range(kh) for b in range(kw)
                        if 0 <= r * sh + a - pt < H and 0 <= s * sw + b - pl < W])
    return out


def _per_entry(v, n):
    """Numbers for equal blocks of ``n`` entries, one per entry."""
    if len(v) == 0 or n % len(v):
        raise ValueError(f"{len(v)} numbers for {n} entries: give one, one per channel or one "
                         "per entry")
    b = n // len(v)
    return [v[j // b] for j in range(n)]


def _expand(nodes: Sequence[dict], n: int) -> list[tuple]:
    """The operations of ``Cert.readIntOp``: ``("lin", src, zero, rows, bias, bits)``,
    ``("add", a, b, bits)``, ``("pool", src, groups)``, ``("requant", src, law, params, zero)`` with
    ``params`` a dictionary per entry, ``("clamp", src, lo, hi)``."""
    sizes, ops = [n], []
    for k, o in enumerate(nodes):
        src, op = o.get("input", k), o["op"]
        z, bits = o.get("inputZero", 0), o.get("accumulatorBits", 32)
        m = sizes[src]
        if op == "conv2d":
            K, g = o["kernel"], o.get("groups", 1)
            H, W = o["height"], o["width"]
            per, out_per = o["channels"] // g, len(K) // g
            wins = _windows(o, len(K[0][0]), len(K[0][0][0]))
            rows, bias = [], []
            for c, ko in enumerate(K):
                first = c // out_per * per
                for win in wins:
                    rows.append([(((first + i) * H + r) * W + s, kc[a][b])
                                 for i, kc in enumerate(ko) for a, b, r, s in win if kc[a][b]])
                    bias.append(o["bias"][c])
            ops.append(("lin", src, z, rows, bias, bits))
            size = len(rows)
        elif op == "dense":
            rows = [[(j, w) for j, w in enumerate(row) if w] for row in o["weights"]]
            ops.append(("lin", src, z, rows, list(o["bias"]), bits))
            size = len(rows)
        elif op == "scale":
            ops.append(("lin", src, z, [[(j, o["factor"])] for j in range(m)], [0] * m, bits))
            size = m
        elif op == "add":
            a, b = o["inputs"]
            ops.append(("add", a, b, bits))
            size = sizes[a]
        elif op in ("sumpool2d", "maxpool2d"):
            H, W = o["height"], o["width"]
            groups = [[(c * H + r) * W + s for _, _, r, s in win]
                      for c in range(o["channels"]) for win in _windows(o, *o["size"])]
            size = len(groups)
            if op == "maxpool2d":
                ops.append(("pool", src, groups))
            else:
                ops.append(("lin", src, z, [[(j, 1) for j in g] for g in groups], [0] * size,
                            bits))
        elif op == "select":
            ops.append(("pool", src, [[i] for i in o["indices"]]))
            size = len(o["indices"])
        elif op == "requantize":
            if o["law"] == AVERAGE_LAW:
                params = [{"divisor": d} for d in o["divisor"]]
            elif o["law"] in FIXED_LAWS:
                params = [{"multiplier": M, "shift": s}
                          for M, s in zip(o["multiplier"], o["shift"])]
            else:
                params = [{"multiplier": Fraction(v)} for v in o["multiplier"]]
            ops.append(("requant", src, o["law"], _per_entry(params, m), o.get("outputZero", 0)))
            size = m
        elif op == "clamp":
            ops.append(("clamp", src, o["min"], o["max"]))
            size = m
        else:
            raise ValueError(f"nodes[{k}]: unknown operation {op!r}")
        sizes.append(size)
    return ops


def _run(ops, x):
    """The vectors of all the nodes, exactly."""
    vals = [[int(v) for v in x]]
    for op in ops:
        kind, v = op[0], vals[op[1]]
        if kind == "lin":
            _, _, z, rows, bias, _ = op
            y = [b + sum(w * (v[j] - z) for j, w in row) for row, b in zip(rows, bias)]
        elif kind == "add":
            y = [a + b for a, b in zip(v, vals[op[2]])]
        elif kind == "pool":
            y = [max(v[j] for j in g) for g in op[2]]
        elif kind == "requant":
            y = [op[4] + requantize(op[2], a, **p) for a, p in zip(v, op[3])]
        else:
            y = [max(op[2], min(op[3], a)) for a in v]
        vals.append(y)
    return vals


def int_graph_eval(nodes: Sequence[dict], x: Sequence[int]) -> list[int]:
    """The output of an integer network (``nodes`` as in a ``quantized-graph-proof`` certificate)
    for the integer input ``x``, exactly: ``IntGraph.out``."""
    return _run(_expand(nodes, len(x)), x)[-1]


# ---------------------------------------------------------------------------------------------
# A simple quantisation
# ---------------------------------------------------------------------------------------------

def _float_run(nodes, x):
    """The outputs of the operations of a floating-point network of ``quantize_graph``."""
    vals = [[float(v) for v in x]]
    for k, o in enumerate(nodes):
        v = vals[o.get("input", k)]
        if o["op"] == "add":
            a, b = o["inputs"]
            y = [p + q for p, q in zip(vals[a], vals[b])]
        elif o["op"] in ("conv2d", "dense"):
            y = [b + sum(w * v[j] for j, w in row) for row, b in
                 zip(*_expand([dict(o, input=0)], len(v))[0][3:5])]
        elif o["op"] == "maxpool2d":
            y = [max(v[j] for j in g) for g in _expand([dict(o, input=0)], len(v))[0][2]]
        elif o["op"] == "avgpool2d":
            y = [sum(v[j] for j, _ in g) / len(g)
                 for g in _expand([dict(o, op="sumpool2d", input=0)], len(v))[0][3]]
        else:
            raise ValueError(f"nodes[{k}]: unknown operation {o['op']!r}")
        act = o.get("activation")
        if act not in (None, "relu", "relu6"):
            raise ValueError(f"nodes[{k}].activation: relu or relu6 expected")
        if act:
            y = [max(0.0, a) for a in y]
        if act == "relu6":
            y = [min(6.0, a) for a in y]
        vals.append(y)
    return vals


def _flat(v):
    return [a for b in v for a in _flat(b)] if isinstance(v, (list, tuple)) else [v]


def _map(f, v):
    return [_map(f, a) for a in v] if isinstance(v, (list, tuple)) else f(v)


def _reference(nodes, sizes):
    """The operations of a network of ``quantize_graph`` as those of ``net-graph-bounds``, and the
    node of these for each of its own."""
    out: list[dict] = []
    at = [0]

    def push(o):
        out.append(o)
        return len(out)

    for k, o in enumerate(nodes):
        base = {"input": at[o.get("input", k)]}
        shape = {f: o[f] for f in ("channels", "height", "width", "size", "stride") if f in o}
        op, act, pad = o["op"], o.get("activation"), o.get("padding", (0, 0, 0, 0))
        even = pad[0] == pad[2] and pad[1] == pad[3]
        if op == "add":
            n = push({"op": "add", "inputs": [at[i] for i in o["inputs"]]})
        elif op == "dense":
            n = push({"op": "dense", **base, "weights": o["weights"], "bias": o["bias"]})
        elif op == "conv2d" and even and o.get("groups", 1) == 1:
            n = push({"op": op, **base, **shape, "padding": [pad[0], pad[1]],
                      "kernel": o["kernel"], "bias": o["bias"]})
        elif op == "maxpool2d":
            groups = _expand([dict(o, input=0)], sizes[o.get("input", k)])[0][2]
            n = push({"op": "maxpool", **base, "groups": groups})
        else:
            avg = op == "avgpool2d"
            _, _, _, rows, bias, _ = _expand(
                [dict(o, op="sumpool2d" if avg else op, input=0)], sizes[o.get("input", k)])[0]
            if avg:
                rows = [[(j, Fraction(1, len(row))) for j, _ in row] for row in rows]
            n = push({"op": "sparse", **base, "bias": bias,
                      "rows": [[[j, fraction_text(Fraction(w))] for j, w in row]
                               for row in rows]})
        if act:
            n = push({"op": "relu", "input": n})
        if act == "relu6":              # min(6, y) = 6 - max(0, 6 - y)
            for _ in range(2):
                n = push({"op": "scale", "input": n, "channels": 1, "scale": [-1], "shift": [6]})
                if _ == 0:
                    n = push({"op": "relu", "input": n})
        at.append(n)
    for k, o in enumerate(out):
        if o.get("input") == k:
            del o["input"]
    return out, at


def quantize_graph(nodes: Sequence[dict], *, inputs: Sequence[Sequence[float]], law: str) -> dict:
    """An 8-bit integer network from a small floating-point one, in the usual way of the runtime
    whose rule is ``law``: a dictionary with the integer ``nodes`` of a certificate, and the
    ``inputScale``, ``inputZero``, ``outputScale`` and ``outputZero`` that give the real numbers
    ``scale · (integer − zero)``. For ``quantized_graph_gap_certificate`` it also has the
    ``reference``, the original as the operations of a ``net-graph-bounds`` certificate, and the
    ``tensors`` that both networks compute.

    ``nodes``: ``conv2d`` (``channels``, ``height``, ``width``, ``kernel``, ``bias``, and ``groups``,
    ``stride``, ``padding``), ``dense`` (``weights``, ``bias``), ``add`` (``inputs``),
    ``maxpool2d`` and ``avgpool2d`` (``channels``, ``height``, ``width``, ``size``, ``stride``,
    ``padding``), each with an optional ``activation``, ``"relu"`` or ``"relu6"``. ``inputs`` are
    examples of inputs: they give the range of each tensor. The weights have a scale per output
    channel (convolutions) or per matrix (dense), and biases of 32 bits. A producer's choice, not
    checked: a certificate is about the integer network that results."""
    fixed = law in FIXED_LAWS
    lite = fixed or law == XNNPACK_LAW
    if not fixed and law not in FACTOR_LAWS:
        raise ValueError(f"unknown law {law!r}")
    runs = [_float_run(nodes, x) for x in inputs]
    qlo, qhi = INT8

    def params(i):
        lo = min(0.0, min(min(r[i]) for r in runs))
        hi = max(0.0, max(max(r[i]) for r in runs))
        scale = _float32((hi - lo) / (qhi - qlo) or 1.0)
        return scale, max(qlo, min(qhi, round(qlo - Fraction(lo) / scale)))

    quant = [params(0)]
    out: list[dict] = []
    at = [0]                           # the integer node of each floating-point one

    def push(o):
        out.append(o)
        return len(out)

    def rescale(src, factors, zero):
        o: dict = {"op": "requantize", "input": src, "law": law}
        if fixed:
            pairs = [fixed_point_multiplier(f) for f in factors]
            o["multiplier"], o["shift"] = [p[0] for p in pairs], [p[1] for p in pairs]
        else:
            o["multiplier"] = [fraction_text(f) for f in factors]
        return push(dict(o, outputZero=zero))

    def ratio(top, bottom):
        """The factor of two scales, or of a product of scales, as the runtime computes it."""
        f = _float32 if law in FLOAT32_LAWS else Fraction
        return Fraction(f(Fraction(f(top)) / Fraction(f(bottom))))

    for k, o in enumerate(nodes):
        src = o.get("input", k)
        op, act = o["op"], o.get("activation")
        # a pooling keeps the scale of its input where the runtime asks for it
        keep = op == "maxpool2d" or (op == "avgpool2d" and lite)
        (s, z), base = quant[src], {"input": at[src]}
        so, zo = (s, z) if keep else params(k + 1)
        shape = {f: o[f] for f in ("channels", "height", "width", "size", "stride", "padding",
                                   "groups") if f in o}
        if op in ("conv2d", "dense"):
            W = o["kernel"] if op == "conv2d" else o["weights"]
            tops = [max(map(abs, _flat(w))) or 1.0 for w in W]
            if op == "dense":
                tops = [max(tops)] * len(W)
            ws = [_float32(t / WEIGHT_MAX) for t in tops]
            ints = [_map(lambda v, w=w: max(-WEIGHT_MAX, min(WEIGHT_MAX, round(Fraction(v) / w))),
                         row) for row, w in zip(W, ws)]
            bias = [round(Fraction(b) / (s * w)) for b, w in zip(o["bias"], ws)]
            n = push({"op": op, **base, **shape, "kernel" if op == "conv2d" else "weights": ints,
                      "bias": bias, "inputZero": z})
            factors = [ratio(s * w, so) for w in ws]
            n = rescale(n, factors if op == "conv2d" else factors[:1], zo)
        elif op == "maxpool2d":
            n = push({"op": op, **base, **shape})
        elif op == "avgpool2d":
            counts = [len(g) for g in _windows(o, *o["size"])] * o["channels"]
            if lite:
                n = push({"op": "sumpool2d", **base, **shape})
                n = push({"op": "requantize", "input": n, "law": AVERAGE_LAW,
                          "divisor": counts if len(set(counts)) > 1 else counts[:1]})
            else:
                n = push({"op": "sumpool2d", **base, **shape, "inputZero": z})
                fs = [ratio(s, so * c) for c in counts]
                n = rescale(n, fs if len(set(fs)) > 1 else fs[:1], zo)
        else:
            a, b = o["inputs"]
            (sa, za), (sb, zb) = quant[a], quant[b]
            if fixed:
                # the addition of LiteRT: both terms to a common scale, then the sum to the output's
                top = 2 * max(sa, sb)
                ids = [rescale(push({"op": "scale", "input": at[i], "inputZero": zi,
                                     "factor": 1 << ADD_SHIFT}), [si / top], 0)
                       for i, si, zi in ((a, sa, za), (b, sb, zb))]
                n = rescale(push({"op": "add", "inputs": ids}), [top / (so * 2 ** ADD_SHIFT)], zo)
            elif law == "onnx-qlinear-10":
                # one rounding of the exact sum, over a common denominator
                fa, fb = sa / so, sb / so
                den = math.lcm(fa.denominator, fb.denominator)
                ids = [push({"op": "scale", "input": at[i], "inputZero": zi,
                             "factor": int(f * den), "accumulatorBits": 0})
                       for i, f, zi in ((a, fa, za), (b, fb, zb))]
                n = rescale(push({"op": "add", "inputs": ids, "accumulatorBits": 0}),
                            [Fraction(1, den)], zo)
            else:
                raise ValueError(f"nodes[{k}]: the additions of ONNX Runtime and XNNPACK are not "
                                 "among the laws; use onnx-qlinear-10 or a fixed-point law")
        lo = max(qlo, zo) if act else qlo
        hi = min(qhi, zo + round(6 / so)) if act == "relu6" else qhi
        if op != "maxpool2d" or act:
            n = push({"op": "clamp", "input": n, "min": lo, "max": hi})
        quant.append((so, zo))
        at.append(n)
    for k, o in enumerate(out):        # the default input is the node just before
        if o.get("input") == k:
            del o["input"]
    reference, there = _reference(nodes, [len(v) for v in runs[0]])
    tensors = [{"reference": r, "node": i, "scale": fraction_text(s), "zero": z}
               for r, i, (s, z) in zip(there[1:], at[1:], quant[1:])]
    return {"nodes": out, "inputScale": quant[0][0], "inputZero": quant[0][1],
            "outputScale": quant[-1][0], "outputZero": quant[-1][1],
            "reference": reference, "tensors": tensors}


# ---------------------------------------------------------------------------------------------
# The certificate
# ---------------------------------------------------------------------------------------------

def quantized_graph_proof_certificate(*, nodes: Sequence[dict], input_low: Sequence[int],
                                      input_high: Sequence[int], claims: Sequence,
                                      samples: Sequence | None = None, max_leaves: int = 2000,
                                      name: str | None = None) -> dict:
    """A ``quantized-graph-proof`` certificate: every integer input of the box gives an output ``y``
    of the integer network ``nodes`` that meets every claim. A claim is a pair ``(objective, bound)``
    of integers, for ``objective · y ≤ bound``, or a list of such pairs, of which at least one must
    hold. ``samples``: pairs of an input and the output that the runtime gave, which the checker
    compares with its own.

    The proof splits clamps and bounds each case by going back through the operations. Needs numpy;
    scipy keeps large sparse layers small. Raises ``IntGraphCounterexample`` when the claim is false
    and an input that shows it is found, and ``ValueError`` when no proof is found within
    ``max_leaves`` leaves."""
    from ._int_graph_backward import search

    lo, hi = [int(a) for a in input_low], [int(a) for a in input_high]
    if len(lo) != len(hi) or any(a > b for a, b in zip(lo, hi)):
        raise ValueError("input_low, input_high: two lists of the same length, in order")
    clauses, lits = [], []
    for cl in claims:
        several = isinstance(cl, list)
        pairs = [([int(a) for a in c], int(d)) for c, d in (cl if several else [cl])]
        if not pairs:
            raise ValueError("claims: an empty list of inequalities")
        dicts = [{"objective": c, "bound": d} for c, d in pairs]
        clauses.append(pairs)
        lits.append({"anyOf": dicts} if several else dicts[0])
    if not clauses:
        raise ValueError("claims: at least one")
    ops = _expand(nodes, len(lo))

    def test(x):
        """Raise if the integer input ``x`` breaks a claim."""
        y = _run(ops, x)[-1]
        for i, cl in enumerate(clauses):
            vals = [sum(a * b for a, b in zip(c, y)) for c, _ in cl]
            if all(v > d for v, (_, d) in zip(vals, cl)):
                raise IntGraphCounterexample(
                    x, y, f"claim {i} is false: the input {list(x)} gives the output {y}, with "
                          f"objective · output = {vals[0] if len(vals) == 1 else vals} above "
                          f"{cl[0][1] if len(cl) == 1 else [d for _, d in cl]}")

    proof = search(ops, lo, hi, clauses, max_leaves, test)
    if proof is None:
        raise ValueError(f"no proof found within {max_leaves} leaves")
    cert: dict = {"kind": "quantized-graph-proof", "nodes": [dict(o) for o in nodes],
                  "inputLow": lo, "inputHigh": hi, "claims": lits}
    if samples:
        cert["samples"] = [{"input": [int(a) for a in x], "output": [int(a) for a in y]}
                           for x, y in samples]
    cert["proof"] = proof
    if name is not None:
        cert["name"] = name
    return cert
