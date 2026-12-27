"""Producer of ``onnx-vnnlib-proof`` certificates: a VNN-LIB query (version 1 or 2.0) on the
networks of ONNX files has no solution.

The checker reads both files itself, so nothing here is trusted. This module reads them again, in
the same way, to search for the proof: the same operations in the same order
(``Englib.Core.NeuralNet.OnnxFile``), the same graph for several networks (``Onnx.graphOf``) and
the same disjuncts, since a proof names nodes and entries by their numbers. A difference gives a
certificate that is refused.

``OnnxNet`` is a network as read: ``run`` evaluates it, exactly but for sigmoids, tanh and softmax.
"""

from __future__ import annotations

import hashlib
import itertools
import math
import re
import struct
from fractions import Fraction
from pathlib import Path
from typing import Mapping, Sequence

from .onnx_net import _F32_DEFAULT_ALPHA, _F32_DEFAULT_EPSILON, _attrs, _fields, _ints, _str, _strs
from .vnnlib import _VARIABLE, _fail, _sexprs, _show, parse_vnnlib

__all__ = ["OnnxNet", "OnnxVnnlibCounterexample", "onnx_vnnlib_proof_certificate"]

#: Networks with at most this many free inputs are proved by halving the input box first.
FEW_INPUTS = 8

_FLOATS = {1: ("f", 4), 10: ("e", 2), 11: ("d", 8)}
_INTS = {6: ("i", 4), 7: ("q", 8), 9: ("B", 1)}


class OnnxVnnlibCounterexample(ValueError):
    """The query has a solution: ``input``, the entries of all the inputs (exact fractions, except
    for networks with a sigmoid, a tanh or a softmax, which are computed in floating point), with
    the values ``output``, meets every atom of the disjunct number ``disjunct``."""

    def __init__(self, disjunct: int, x: Sequence, y: Sequence):
        self.disjunct, self.input, self.output = disjunct, list(x), list(y)
        super().__init__(f"the query has a solution: the input {[float(a) for a in x]} gives "
                         f"{[float(a) for a in y]} (disjunct {disjunct})")


# ---------------------------------------------------------------------------------------------
# ONNX files
# ---------------------------------------------------------------------------------------------

def _tensor(b: bytes):
    """A TensorProto: its name, dims and flat values (floats, integers, or fractions)."""
    fs = _fields(b)
    name, dims = _str(fs, 8), _ints(fs, 1)
    kind = next((v for n, _, v in fs if n == 2), 0)
    if any(n == 14 and v for n, _, v in fs):
        raise ValueError(f"ONNX: tensor {name!r} is stored in another file")
    raw = next((v for n, _, v in fs if n == 9), None)
    if kind in _FLOATS or kind in _INTS:
        code, w = (_FLOATS | _INTS)[kind]
        if raw is not None:
            vals = list(struct.unpack(f"<{len(raw) // w}{code}", raw))
        elif kind in (1, 11):
            data = b"".join(v if t == 2 else v.to_bytes(w, "little")
                            for n, t, v in fs if n == (4 if kind == 1 else 10))
            vals = list(struct.unpack(f"<{len(data) // w}{code}", data))
        elif kind == 10:
            vals = [struct.unpack("<e", v.to_bytes(2, "little"))[0] for v in _ints(fs, 5)]
        else:
            vals = _ints(fs, 7 if kind == 7 else 5)
    elif kind == 16:
        words = _ints(fs, 5) if raw is None else struct.unpack(f"<{len(raw) // 2}H", raw)
        vals = [struct.unpack("<f", struct.pack("<I", v << 16))[0] for v in words]
    else:
        raise ValueError(f"ONNX: tensor {name!r} has the unsupported data type {kind}")
    if len(vals) != math.prod(dims) or not all(map(math.isfinite, vals)):
        raise ValueError(f"ONNX: tensor {name!r}: {len(vals)} values for {dims}, or one that is "
                         "not finite")
    return name, (dims, vals)


#: ``maxCard`` of the checker: the most entries of a tensor that it reads.
MAX_ENTRIES = 2 ** 24


def _bcast(out, s):
    """For each entry of a tensor of shape ``out``, the entry of one of shape ``s`` broadcast to
    it."""
    ix = [0]
    s = [1] * (len(out) - len(s)) + list(s)
    step = math.prod(s)
    for d, e in zip(out, s):
        step //= e
        ix = [i + (0 if e == 1 else k * step) for i in ix for k in range(d)]
    return ix


def _both(s, t):
    n = max(len(s), len(t))
    s, t = [1] * (n - len(s)) + list(s), [1] * (n - len(t)) + list(t)
    if any(d != e and 1 not in (d, e) for d, e in zip(s, t)):
        raise ValueError(f"ONNX: the shapes {s} and {t} cannot be broadcast together")
    return [d if e == 1 else e for d, e in zip(s, t)]


def _times(a, b):
    return b if a == 1 else Fraction(a) * Fraction(b)


def _inv_sqrt(d: Fraction) -> Fraction:
    """``invSqrt`` of the checker: ``1 / √d`` rounded down to a multiple of ``2^(−64)``."""
    return Fraction(math.isqrt(math.floor(Fraction(2 ** 128) / d)), 2 ** 64)


class OnnxNet:
    """The network of an ONNX file (its bytes), as the checker reads it.

    ``inputs`` are the shapes of the inputs, ``ops`` the operations, in the form of ``_expand``
    (``("affine", node, rows, terms)``, ``("relu", node)``, …), ``outputs`` the nodes and shapes of
    the outputs, and ``tensors`` those of every tensor by name. ``shapes``: the shapes of the
    inputs, when a property gives them. Raises ``ValueError`` on what is not supported, with the
    operator's name."""

    def __init__(self, data: bytes, shapes: Sequence[Sequence[int]] | None = None):
        model = _fields(bytes(data))
        graph = next((v for n, _, v in model if n == 7), None)
        if graph is None:
            raise ValueError("ONNX: no graph")
        versions = {next((v for m, _, v in _fields(o) if m == 2), 0) for n, _, o in model
                    if n == 8 and _str(_fields(o), 1) in ("", "ai.onnx")}
        if len(versions) != 1:
            raise ValueError("ONNX: one version of the standard operator set is expected")
        self.opset = versions.pop()
        self.ops: list = []
        self.size: list = []
        self.env: dict = {}                 # name -> ("const", dims, values) or ("node", i, shape)
        gf = _fields(graph)
        #: The name of a tensor too large for the checker, if there is one.
        self.too_large = None
        for n, _, v in gf:
            if n == 5:
                name, (dims, vals) = _tensor(v)
                self.env[name] = ("const", dims, vals)
                if math.prod(dims) > MAX_ENTRIES:
                    self.too_large = name
        infos = [(name, dims) for name, dims in map(self._info, (v for n, _, v in gf if n == 11))
                 if name not in self.env]
        self.inputs = []
        for i, (name, dims) in enumerate(infos):
            if shapes is not None:
                dims = list(shapes[i])
            elif dims is None or None in dims[1:]:
                raise ValueError(f"ONNX: the shape of the input {name} is not in the file")
            self.inputs.append([1 if d is None else d for d in dims])
        off, self.size = 0, [sum(map(math.prod, self.inputs))]
        for (name, _), s in zip(infos, self.inputs):
            if len(infos) == 1:
                self.env[name] = ("node", 0, s)
            else:
                self._pick(name, 0, range(off, off + math.prod(s)), s)
                off += math.prod(s)
        for n, _, v in gf:
            if n == 1:
                nf = _fields(v)
                attrs = {k: a for k, a in _attrs([f for f in nf if f[0] != 5 or
                                                  _str(_fields(f[2]), 1) != "value"]).items()}
                for f in nf:
                    if f[0] == 5 and _str(_fields(f[2]), 1) == "value":
                        attrs["value"] = _tensor(next(x for m, _, x in _fields(f[2]) if m == 5))[1]
                ins = _strs(nf, 1)
                self._node(_str(nf, 4), ins, _strs(nf, 2), attrs)
        self.outputs = [self._get(_str(_fields(v), 1), "output") for n, _, v in gf if n == 12]
        self.tensors = {k: v[1:] for k, v in self.env.items() if v[0] == "node"}

    @staticmethod
    def _info(b: bytes):
        fs = _fields(b)
        t = next((v for n, _, v in fs if n == 2), b"")
        tt = next((v for n, _, v in _fields(t) if n == 1), b"")
        sh = next((v for n, _, v in _fields(tt) if n == 2), None)
        dims = None if sh is None else [next((v for m, _, v in _fields(d) if m == 1), None)
                                        for n, _, d in _fields(sh) if n == 1]
        return _str(fs, 1), dims

    # -- the operations ---------------------------------------------------------------------

    def _push(self, op, n: int) -> int:
        self.ops.append(op)
        self.size.append(n)
        return len(self.ops)

    def _emit(self, out: str, op, shape):
        self.env[out] = ("node", self._push(op, math.prod(shape)), list(shape))

    def _pick(self, out: str, src: int, ix, shape, terms=None):
        self._emit(out, _pick_op(src, ix, terms), shape)

    def _get(self, name: str, op: str):
        if self.env.get(name, ("",))[0] != "node":
            raise ValueError(f"ONNX {op}: {name!r} is not a tensor computed before it")
        return self.env[name][1:]

    def _const(self, name: str, op: str):
        if self.env.get(name, ("",))[0] != "const":
            raise ValueError(f"ONNX {op}: only a constant is supported for {name!r}")
        return self.env[name][1:]

    def _matrix(self, out, src, m, k, n, ia, by_column, B, terms, shape, al=1):
        """``y_ij = al Σ_l x[ia(i, l)] b_lj + terms``, with the ``k × n`` matrix ``b`` in ``B`` row
        by row, or column by column."""
        cols: list = [[] for _ in range(n)]
        for e in itertools.compress(range(k * n), B):   # the entries that are not 0
            ell, j = (e % k, e // k) if by_column else divmod(e, n)
            cols[j].append((ell, _times(al, B[e])))
        rows = [[(ia(i, ell), w) for ell, w in col] for i in range(m) for col in cols]
        self._emit(out, ("affine", src, rows, terms), shape)

    def _lin(self, out, src, xs, cs, s, t):
        """``s x + t`` with broadcasting; ``s`` and ``t`` are lists of the shape ``cs``, or
        numbers."""
        o = _both(xs, cs)
        xi, ci = _bcast(o, xs), _bcast(o, cs)
        fac = [s[c] for c in ci] if isinstance(s, list) else [s] * len(xi)
        add = [t[c] for c in ci] if isinstance(t, list) else [t] * len(xi)
        rows = [[(i, w)] if w != 0 else [] for i, w in zip(xi, fac)]
        self._emit(out, ("affine", src, rows, add), o)

    def _node(self, op: str, ins, outs, at):
        out = outs[0]

        def arg(i):
            return ins[i] if i < len(ins) else ""

        if op == "Constant":
            (kind, v), = at.items()
            self.env[out] = ("const", *v) if kind == "value" else (
                "const", [] if kind in ("value_float", "value_int") else [len(v)],
                [v] if kind in ("value_float", "value_int") else list(v))
        elif op == "Gemm":
            a, sa = self._get(ins[0], op)
            (b0, b1), B = self._const(ins[1], op)
            tA, tB = at.get("transA", 0), at.get("transB", 0)
            m, k = (sa[1], sa[0]) if tA else sa
            n = b0 if tB else b1
            terms = [0] * (m * n)
            if arg(2):
                cs, c = self._const(ins[2], op)
                terms = [_times(at.get("beta", 1), c[i]) for i in _bcast([m, n], cs)]
            self._matrix(out, a, m, k, n,
                         (lambda i, ell: ell * m + i) if tA else (lambda i, ell: i * k + ell),
                         tB != 0, B, terms, [m, n], at.get("alpha", 1))
        elif op == "MatMul":
            if self.env.get(ins[0], ("",))[0] == "const":
                (n, k), A = self._const(ins[0], op)
                b, sb = self._get(ins[1], op)
                if sb not in ([k], [k, 1]):
                    raise ValueError("ONNX MatMul: a constant on the left of more than one column")
                self._matrix(out, b, 1, k, n, lambda i, ell: ell, True, A,
                             [0] * n, [n] if len(sb) == 1 else [n, 1])
                return
            a, sa = self._get(ins[0], op)
            sb, B = self._const(ins[1], op)
            k, n = sa[-1], sb[1] if len(sb) == 2 else 1
            m = math.prod(sa[:-1])
            self._matrix(out, a, m, k, n, lambda i, ell: i * k + ell, False, B,
                         [0] * (m * n), list(sa[:-1]) + ([n] if len(sb) == 2 else []))
        elif op in ("Add", "Sub", "Mul", "Div"):
            self._arith(op, ins, out)
        elif op in ("Relu", "Sigmoid", "Tanh", "LeakyRelu", "Softmax"):
            a, s = self._get(ins[0], op)
            if op == "Softmax":
                axis = at.get("axis", 1 if self.opset < 13 else -1)
                axis = axis + len(s) if axis < 0 else axis
                if math.prod(s[axis:] if self.opset < 13 else s[axis:axis + 1]) != math.prod(s):
                    raise ValueError(f"ONNX Softmax: only over all the entries, not axis {axis} of "
                                     f"{s}")
            expr = (op.lower(), a) if op != "LeakyRelu" else (
                "leaky", a, at.get("alpha", _F32_DEFAULT_ALPHA))
            self._emit(out, expr, s)
        elif op == "Neg":
            a, s = self._get(ins[0], op)
            self._lin(out, a, s, [], -1, 0)
        elif op == "BatchNormalization":
            a, s = self._get(ins[0], op)
            g, b, mu, var = (self._const(i, op)[1] for i in ins[1:5])
            eps = Fraction(at.get("epsilon", _F32_DEFAULT_EPSILON))
            f = [Fraction(p) * _inv_sqrt(Fraction(v) + eps) for p, v in zip(g, var)]
            self._lin(out, a, s, [s[1]] + [1] * (len(s) - 2), f,
                      [Fraction(p) - q * Fraction(r) for p, q, r in zip(b, f, mu)])
        elif op in ("Conv", "MaxPool", "AveragePool", "GlobalMaxPool", "GlobalAveragePool"):
            self._windows(op, ins, out, at)
        elif op in ("Reshape", "Flatten", "Squeeze", "Unsqueeze", "Identity", "Dropout"):
            kind, *rest = self.env[ins[0]]
            s = rest[0] if kind == "const" else rest[1]
            t = self._reshaped(op, ins, at, list(s))
            self.env[out] = (kind, t, rest[1]) if kind == "const" else (kind, rest[0], t)
        elif op in ("Transpose", "Slice"):
            self._rearrange(op, ins, out, at)
        elif op == "Concat":
            self._concat(ins, out, at["axis"])
        else:
            raise ValueError(f"ONNX: the operator {op} is not supported")

    def _arith(self, op, ins, out):
        kinds = [self.env.get(i, ("",))[0] for i in ins]
        if kinds == ["node", "node"] and op in ("Add", "Sub"):
            (a, sa), (b, sb) = (self._get(i, op) for i in ins)
            o = _both(sa, sb)

            def wide(i, s, f):
                if s == o and f == 1:
                    return i
                return self._push(("affine", i, [[(j, f)] for j in _bcast(o, s)],
                                   [0] * math.prod(o)), math.prod(o))
            a = wide(a, sa, 1)
            b = wide(b, sb, -1 if op == "Sub" else 1)
            self._emit(out, ("add", a, b), o)
            return
        if kinds == ["node", "const"]:
            a, s = self._get(ins[0], op)
            cs, c = self._const(ins[1], op)
            fac, add = {"Add": (1, c), "Sub": (1, [-v for v in c]), "Mul": (c, 0),
                        "Div": ([1 / Fraction(v) for v in c] if op == "Div" else 1, 0)}[op]
        elif kinds == ["const", "node"] and op != "Div":
            a, s = self._get(ins[1], op)
            cs, c = self._const(ins[0], op)
            fac, add = {"Add": (1, c), "Sub": (-1, c), "Mul": (c, 0)}[op]
        else:
            raise ValueError(f"ONNX {op}: this product or quotient of tensors is not supported")
        self._lin(out, a, s, cs, fac, add)

    def _windows(self, op, ins, out, at):
        a, s = self._get(ins[0], op)
        if op.startswith("Global"):
            C, H, W = s[1], math.prod(s[2:]), 1
            (kh, kw), at, shape = (H, W), {}, s[:2] + [1] * (len(s) - 2)
        else:
            _, C, H, W = s
            shape = None
        O, Og, Ci, K, b = C, 1, 1, None, []
        if op == "Conv":
            (O, Ci, kh, kw), K = self._const(ins[1], op)
            Og = O // at.get("group", 1)
            b = self._const(ins[2], op)[1] if len(ins) > 2 and ins[2] else [0] * O
        elif shape is None:
            kh, kw = at["kernel_shape"]
        (sh, sw), (dh, dw) = at.get("strides", [1, 1]), at.get("dilations", [1, 1])
        pads, auto = at.get("pads", [0] * 4), at.get("auto_pad", "NOTSET")
        size, lead = [], []
        for n, k, st, d, pb, pe in ((H, kh, sh, dh, pads[0], pads[2]),
                                    (W, kw, sw, dw, pads[1], pads[3])):
            length = (k - 1) * d + 1
            if auto.startswith("SAME"):
                if d != 1:
                    raise ValueError(f"ONNX {op}: auto_pad = {auto} with a dilation")
                o = (n + st - 1) // st
                pad = max(0, (o - 1) * st + length - n)
                pb = pad // 2 if auto == "SAME_UPPER" else pad - pad // 2
            else:
                o, short = divmod(n + pb + pe - length, st)
                o += 1
                if short and at.get("ceil_mode", 0):
                    raise ValueError(f"ONNX {op}: ceil_mode = 1 with a last window cut short")
            size.append(o)
            lead.append(pb)
        oH, oW = size

        def cells(y, x):
            """The entries of a window: its number in the kernel, its row and column."""
            for i in range(kh):
                r = y * sh + i * dh - lead[0]
                if 0 <= r < H:
                    for j in range(kw):
                        c = x * sw + j * dw - lead[1]
                        if 0 <= c < W:
                            yield i * kw + j, r * W + c
        spots = [list(cells(y, x)) for y in range(oH) for x in range(oW)]
        shape = shape or [1, O, oH, oW]
        if op == "AveragePool" and not at.get("count_include_pad", 0) and any(
                len(cs) < kh * kw for cs in spots):
            raise ValueError("ONNX AveragePool: count_include_pad = 0 with windows over padding")
        if "Max" in op:
            groups = [[c * H * W + p for _, p in cs] for c in range(C) for cs in spots]
            self._emit(out, ("max", a, groups), shape)
            return
        rows, terms = [], []
        for o in range(O):
            base = [(o // Og * Ci + c, (o * Ci + c) * kh * kw) for c in range(Ci)]
            for cs in spots:
                if K is None:
                    rows.append([(o * H * W + p, Fraction(1, kh * kw)) for _, p in cs])
                else:
                    rows.append([(g * H * W + p, K[q + e]) for g, q in base for e, p in cs
                                 if K[q + e] != 0])
                terms.append(b[o] if b else 0)
        self._emit(out, ("affine", a, rows, terms), shape)

    def _axes(self, ins, at, i=1):
        if self.opset < 13:
            return at.get("axes")
        return self._const(ins[i], "axes")[1] if len(ins) > i and ins[i] else None

    def _reshaped(self, op, ins, at, s):
        if op == "Reshape":
            t = [s[i] if d == 0 else d for i, d in enumerate(self._const(ins[1], op)[1])]
            if -1 in t:
                t[t.index(-1)] = math.prod(s) // -math.prod(t)
            return t
        if op == "Flatten":
            a = at.get("axis", 1)
            a = a + len(s) if a < 0 else a
            return [math.prod(s[:a]), math.prod(s[a:])]
        if op == "Squeeze":
            axes = self._axes(ins, at)
            drop = [i for i, d in enumerate(s) if d == 1] if axes is None else [
                a % len(s) for a in axes]
            return [d for i, d in enumerate(s) if i not in drop]
        if op == "Unsqueeze":
            axes = self._axes(ins, at)
            r = len(s) + len(axes)
            new, rest = {a % r for a in axes}, iter(s)
            return [1 if i in new else next(rest) for i in range(r)]
        return s

    def _rearrange(self, op, ins, out, at):
        a, s = self._get(ins[0], op)
        dims = [(d, math.prod(s[i + 1:])) for i, d in enumerate(s)]
        first = 0
        if op == "Transpose":
            dims = [dims[p] for p in at.get("perm", range(len(s))[::-1])]
        else:
            if self.opset < 10:
                starts, ends, axes, steps = at["starts"], at["ends"], at.get("axes"), None
            else:
                starts, ends = (self._const(i, op)[1] for i in ins[1:3])
                axes, steps = (self._const(ins[i], op)[1] if len(ins) > i and ins[i] else None
                               for i in (3, 4))
            for ax, b, e, p in zip(axes or range(len(starts)), starts, ends,
                                   steps or [1] * len(starts)):
                r = range(s[ax])[b:e:p]
                first += r[0] * dims[ax][1]
                dims[ax] = (len(r), dims[ax][1] * p)
        ix = [first]
        for d, t in dims:
            ix = [i + k * t for i in ix for k in range(d)]
        self._pick(out, a, ix, [d for d, _ in dims])

    def _concat(self, ins, out, axis):
        vals = [self.env[i] for i in ins]
        shapes = [v[1] if v[0] == "const" else v[2] for v in vals]
        axis %= len(shapes[0])
        o = list(shapes[0])
        o[axis] = sum(s[axis] for s in shapes)
        inner, total = math.prod(o[axis + 1:]), math.prod(o)
        terms: list = [0] * total
        parts, off = [], 0
        for v, s in zip(vals, shapes):
            d = s[axis]
            ix: list = [None] * total
            for k in range(math.prod(s)):
                at_ = (k // inner // d * o[axis] + k // inner % d + off) * inner + k % inner
                if v[0] == "const":
                    terms[at_] = v[2][k]
                else:
                    ix[at_] = k
            if v[0] == "node":
                parts.append((v[1], ix))
            off += d
        last = None
        for i, ix in parts:
            node = self._push(_pick_op(i, ix, terms if last is None else None), total)
            last = node if last is None else self._push(("add", last, node), total)
        self.env[out] = ("node", last, o)

    # -- its values --------------------------------------------------------------------------

    def run(self, x: Sequence) -> list:
        """The vectors of all the nodes for the input vector ``x`` (see ``_run``)."""
        return _run(self.ops, x)


def _pick_op(src, ix, terms=None):
    return ("affine", src, [[] if i is None else [(i, 1)] for i in ix],
            [terms[k] if terms is not None and i is None else 0 for k, i in enumerate(ix)])


def _run(ops, x) -> list:
    """The vectors of all the nodes: exact fractions, but for what follows a sigmoid, a tanh or a
    softmax (floats)."""
    vals = [[Fraction(a) for a in x]]
    for op in ops:
        kind, v = op[0], vals[op[1]]
        num = float if v and isinstance(v[0], float) else Fraction
        if kind == "affine":
            y = [sum((num(w) * v[j] for j, w in row), num(b)) for row, b in zip(op[2], op[3])]
        elif kind in ("relu", "leaky"):
            a = num(op[2]) if kind == "leaky" else 0
            y = [t if t >= 0 else a * t for t in v]
        elif kind == "add":
            y = [s + t for s, t in zip(v, vals[op[2]])]
        elif kind == "max":
            y = [max(v[j] for j in g) for g in op[2]]
        elif kind == "softmax":
            top = max(v)
            e = [math.exp(t - top) for t in v]
            y = [t / sum(e) for t in e]
        elif kind == "tanh":
            y = [math.tanh(t) for t in v]
        else:
            y = [1 / (1 + math.exp(-t)) if t > -700 else 0.0 for t in v]
        vals.append(y)
    return vals


# ---------------------------------------------------------------------------------------------
# queries
# ---------------------------------------------------------------------------------------------

class _Query:
    """A query of version 1 or 2.0: its networks (``name``, ``same``, the shapes of the inputs, and
    the values named: pairs of a shape and an inner tensor's name, or ``None`` for an output), and
    its assertions rewritten in version 1, on ``X_i`` and ``Y_j``."""

    def __init__(self, text: str):
        m = re.search(r"\(\s*vnnlib-version\s*(<[^>]*>)\s*\)", re.sub(r";[^\n]*", "", text))
        self.nets: list = [("", None, None, None)]
        self.text = text
        self.real = True
        if m is None:
            return
        if m.group(1) != "<2.0>":
            raise ValueError(f"VNN-LIB: version {m.group(1)} is not read")
        # lists in square brackets become one symbol
        text = re.sub(r"\[[^\]]*\]", lambda b: " " + re.sub(r"\s", "", b.group(0)) + " ",
                      re.sub(r";[^\n]*", "", text))
        self.names: dict = {}
        self.nets, asserts, types, n, k = [], [], set(), 0, 0
        for e in _sexprs(text):
            if e[1] == "assert":
                asserts.append(f"(assert {self._formula(e[2])})")
            elif e[1] == "declare-network":
                same, ins, vals = None, [], []
                for t in e[3:]:
                    if t[1] in ("equal-to", "isomorphic-to"):
                        same = (t[1], str(t[2]))
                        continue
                    shape = [int(d) for d in t[4][1:-1].split(",") if d]
                    types.add(str(t[3]))
                    if t[1] == "declare-input":
                        ins.append(shape)
                        self.names[str(t[2])] = ("X", n, shape)
                        n += math.prod(shape)
                    else:
                        vals.append((shape, t[5][1:-1] if t[1] == "declare-hidden" else None))
                        self.names[str(t[2])] = ("Y", k, shape)
                        k += math.prod(shape)
                self.nets.append((str(e[2]), same, ins, vals))
        self.real = types == {"real"}
        self.text = "\n".join([f"(declare-const X_{i} Real)" for i in range(n)]
                              + [f"(declare-const Y_{i} Real)" for i in range(k)] + asserts)

    def _formula(self, e) -> str:
        if not isinstance(e, list):
            if e in self.names:                 # a scalar
                letter, off, shape = self.names[e]
                if shape:
                    _fail(e, "indices are expected")
                return f"{letter}_{off}"
            return str(e)
        items, out = e[1:], []
        while items:
            a = items.pop(0)
            if items and not isinstance(items[0], list) and items[0].startswith("["):
                letter, off, shape = self.names[a]
                ix = [int(d) for d in items.pop(0)[1:-1].split(",") if d]
                if len(ix) != len(shape) or any(i >= d for i, d in zip(ix, shape)):
                    _fail(e, f"the indices {ix} for the shape {shape}")
                for i, d in enumerate(ix):
                    off += d * math.prod(shape[i + 1:])
                out.append(f"{letter}_{off}")
            else:
                out.append(self._formula(a))
        if out[0] == "==":
            out[0] = "="
        if out[0] == "!=":
            return f"(or (< {out[1]} {out[2]}) (< {out[2]} {out[1]}))"
        return "(" + " ".join(out) + ")"


def _equal_inputs(e, found: list):
    """``eqPairs`` of the checker: the pairs of inputs that an assertion says are equal."""
    if isinstance(e, list) and e[1] == "and":
        for a in e[2:]:
            _equal_inputs(a, found)
    elif isinstance(e, list) and e[1] == "=":
        for s, t in zip(e[2:], e[3:]):
            ms = [None if isinstance(a, list) else _VARIABLE.match(a) for a in (s, t)]
            if all(m and m.group(1) == "X" for m in ms):
                found.append(tuple(int(m.group(2)) for m in ms))


def _aliases(n: int, pairs) -> list:
    """``aliases`` of the checker."""
    link = list(range(n))
    for i, j in pairs:
        i, j = min(i, j), max(i, j)
        if j < n and link[j] == j:
            link[j] = i
    for k in range(n):
        link[k] = link[link[k]]
    return link


def _box(n: int, conj):
    """``bounds`` of the checker: the bounds of the inputs that the atoms of a disjunct give."""
    lo: list = [None] * n
    hi: list = [None] * n

    def tighten(terms, k):                      # 0 <= sum w x + k
        ups = []
        for j, w in terms:
            b = hi[j] if w > 0 else lo[j]
            ups.append(None if b is None else w * b)
        s, free = sum((u for u in ups if u is not None), Fraction(0)), ups.count(None)
        for (j, w), u in zip(terms, ups):
            if free > (u is None):
                continue
            v = (-k - (s - (u or 0))) / w
            if w > 0:
                lo[j] = v if lo[j] is None else max(lo[j], v)
            else:
                hi[j] = v if hi[j] is None else min(hi[j], v)

    on = [([(j, -c) for j, c in enumerate(a.x_coef) if c], a.bound) for a in conj
          if not any(a.y_coef)]
    for t in on:
        tighten(*t)
    for _ in range(3):
        for t in on:
            if len(t[0]) != 1:
                tighten(*t)
    return lo, hi


def _merge(n: int, parts):
    """``graphOf`` of the checker: the operations of the networks ``(ins, ops, outs, sizes)`` as one
    graph on ``n`` inputs. ``outs`` are pairs (node, number of entries)."""
    ins, ops, outs = parts[0]
    if len(parts) == 1 and ins == list(range(n)) and [i for i, _ in outs] == [len(ops)]:
        return list(ops)
    out: list = []
    named: list = []
    for ins, ops, outs in parts:
        out.append(_pick_op(0, ins))
        d = len(out)
        for op in ops:
            out.append((op[0], d + op[1], d + op[2]) if op[0] == "add" else
                       (op[0], d + op[1], *op[2:]))
        named += [(d + i, m) for i, m in outs]
    total, off = sum(m for _, m in named), 0
    last = None
    for i, m in named:
        out.append(_pick_op(i, [k - off if off <= k < off + m else None for k in range(total)]))
        if last is not None:
            out.append(("add", last, len(out)))
        last = len(out)
        off += m
    return out


def _reference(path: Path, folder: Path) -> dict:
    return {"file": path.resolve().relative_to(folder.resolve()).as_posix(),
            "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}


def onnx_vnnlib_proof_certificate(networks, property, *, folder=None, max_leaves: int = 4096,
                                  search: str = "auto", hints: Sequence | None = None,
                                  name: str | None = None) -> dict:
    """An ``onnx-vnnlib-proof`` certificate: no input of the networks meets the VNN-LIB query.

    ``networks``: the path of an ONNX file, or a dictionary from the names that a query of version
    2.0 declares to paths. ``property``: the path of the VNN-LIB file. The certificate refers to
    the files by their paths relative to ``folder`` (by default that of the property file), where
    it must be saved, with their SHA-256.

    ``search``: ``"inputs"`` halves the box of the inputs, ``"neurons"`` splits on the signs of
    neurons, ``"auto"`` starts with the first for at most ``FEW_INPUTS`` free inputs. ``hints``: for
    each disjunct, a tree of splits and slopes found by another verifier, or None (see
    ``net_graph_proof_certificate``); the layers are those of the ReLUs of the network. Raises
    ``OnnxVnnlibCounterexample`` when a solution of the query is found, and ``ValueError`` when the
    files cannot be read or no proof is found within ``max_leaves`` leaves per disjunct."""
    prop_path = Path(property)
    folder = prop_path.parent if folder is None else Path(folder)
    query = _Query(prop_path.read_text())
    if isinstance(networks, Mapping):
        paths = {k: Path(v) for k, v in networks.items()}
    else:
        paths = {query.nets[0][0]: Path(networks)}
    if set(paths) != {net[0] for net in query.nets}:
        raise ValueError(f"the query declares the networks {[net[0] for net in query.nets]}")
    entries = [{**({"name": k} if k else {}), "onnx": _reference(p, folder)}
               for k, p in paths.items()]
    cert = {"kind": "onnx-vnnlib-proof", "networks": entries,
            "property": _reference(prop_path, folder)}
    cert["proofs"], twins = _proofs(query, {k: p.read_bytes() for k, p in paths.items()},
                                    max_leaves, search, hints)
    if twins:
        cert["twins"] = [twins]
    if name is not None:
        cert["name"] = name
    return cert


def _proofs(query: _Query, files: Mapping[str, bytes], max_leaves: int, search: str,
            hints: Sequence | None = None) -> tuple:
    """The proof of each disjunct, and the entry of ``twins`` if the networks are nearly the same."""
    n, parts, large = 0, [], None
    for name, _, shapes, values in query.nets:
        net = OnnxNet(files[name], shapes)
        large = large or net.too_large
        size = net.size[0]
        if values is None:
            if len(net.inputs) != 1 or len(net.outputs) != 1:
                raise ValueError("a query of version 1 speaks of one input and one output")
            named = net.outputs
        else:
            outs = iter(net.outputs)
            named = [next(outs) if inner is None else net.tensors[inner] for _, inner in values]
            if [list(s) for _, s in named] != [s for s, _ in values]:
                raise ValueError(f"network {name}: other shapes in the file than in the query")
        parts.append((list(range(n, n + size)), net.ops, [(i, math.prod(s)) for i, s in named]))
        n += size
    m = sum(k for _, _, outs in parts for _, k in outs)
    pairs: list = []
    for e in _sexprs(query.text):
        if e[1] == "assert":
            _equal_inputs(e[2], pairs)
    alias = _aliases(n, pairs)
    text = query.text
    if alias != list(range(n)):
        parts = [([alias[i] for i in ins], ops, outs) for ins, ops, outs in parts]
        head, body = [], []
        for e in _sexprs(text):
            (body if e[1] == "assert" else head).append(_show(e))
        # the inputs that nothing reads any more are 0
        zero = [f"(assert (= X_{k} 0))" for k in range(n) if alias[k] != k]
        text = "\n".join(head + [re.sub(r"\bX_(\d+)\b", lambda v: f"X_{alias[int(v.group(1))]}", a)
                                 for a in body] + zero)
    prop = parse_vnnlib(text)
    if (prop.n_inputs, prop.n_outputs) != (n, m):
        raise ValueError(f"the query has {prop.n_inputs} inputs and {prop.n_outputs} outputs, the "
                         f"networks {n} and {m}")
    ops = _merge(n, parts)
    try:
        shared: dict = {}
        if hints is not None and len(hints) != len(prop.disjuncts):
            raise ValueError(f"hints: one entry for each of the {len(prop.disjuncts)} disjuncts")
        goals = [_goal(i, conj, ops, n, m) for i, conj in enumerate(prop.disjuncts)]
        if large is not None:                   # a solution at most
            try:
                for i, g in enumerate(goals):
                    if g is not None:
                        _prove(i, g, ops, 0, search, shared)
            except OnnxVnnlibCounterexample:
                raise
            except ValueError:
                pass
            raise ValueError(f"the tensor {large!r} has more than the {MAX_ENTRIES} entries that "
                             "the checker reads: no proof can be checked")
        size = len(parts[0][1]) + 1             # with the choice of the inputs
        if len(parts) == 2 and len(parts[1][1]) + 1 == size and hints is None and (
                search != "neurons"):
            proofs = _as_twins(ops, goals, size, max_leaves, search, shared)
            if proofs is not None:
                return proofs, [1, 1 + size, size]
        return [[] if g is None else
                _prove(i, g, ops, max_leaves, search, shared, hints and hints[i])
                for i, g in enumerate(goals)], None
    except OnnxVnnlibCounterexample as err:
        raise OnnxVnnlibCounterexample(err.disjunct, [err.input[k] for k in alias],
                                       err.output) from None


def _goal(i: int, conj, ops, n: int, m: int):
    """The box of a disjunct, the claims of which each input must meet one, and a function that
    raises ``OnnxVnnlibCounterexample`` for a solution. ``None`` if the box is empty."""
    lo, hi = _box(n, conj)
    if None in lo or None in hi:
        side = lo if None in lo else hi
        raise ValueError(f"disjunct {i}: input entry {side.index(None)} has no bound (a box on the "
                         "inputs is required)")
    if any(a > b for a, b in zip(lo, hi)):
        return None
    atoms = [a for a in conj if any(a.y_coef) or sum(c != 0 for c in a.x_coef) != 1]
    zero_x, zero_y = [Fraction(0)] * n, [Fraction(0)] * m
    any_of = [([-c for c in a.x_coef], [-c for c in a.y_coef], -a.bound, not a.strict)
              for a in atoms] or [(zero_x, zero_y, Fraction(-1), False)]

    def test(point):
        x = [min(max(Fraction(float(a)).limit_denominator(10 ** 9), low), up)
             for a, low, up in zip(point, lo, hi)]
        y = _run(ops, x)[-1]
        if all(a.holds(x, y) for a in conj):
            raise OnnxVnnlibCounterexample(i, x, y)

    return lo, hi, any_of, test


def _try_middle(S, any_of, test):
    """Gives the middle of the box of ``S`` to ``test`` if no claim seems to hold there, in floating
    point: a network is slow to evaluate exactly."""
    x = (S.lo + S.hi) / 2
    y = S.run(x[None])[-1][0]
    for a, c, d, _ in any_of:
        d = float(d)
        gap = sum(float(v) * x[j] for j, v in enumerate(a) if v) + sum(
            float(v) * y[j] for j, v in enumerate(c) if v) - d
        if gap < -1e-6 * (1 + abs(d)):
            return
    test(x)


#: Twins are used when they bound better the whole box, or its middle so many times narrower.
PARTS = (1, 8, 64)


def _as_twins(ops, goals, size: int, max_leaves: int, how: str, shared: dict):
    """The proofs of the disjuncts that bound the differences of two networks of ``size`` operations
    with the same shapes, or None: when these bounds are not better, or do not give a proof."""
    from ._box_search import Boxes, Twins, least, prove_all

    some = [g for g in goals if g is not None]
    free = max((sum(a < b for a, b in zip(lo, hi)) for lo, hi, _, _ in some), default=0)
    if not some or (free > FEW_INPUTS and how != "inputs"):
        return None
    pairs = {1 + size + k: 1 + k for k in range(size)}
    S = shared["graph"] = Boxes(ops, *some[0][:2])
    if not Twins.fits(S, pairs):
        return None
    T = Twins(S, pairs)
    # near the leaves, not in the whole box: there no bound says much
    if all(least(T, some[0][2], n) <= least(S, some[0][2], n) for n in PARTS):
        return None
    groups: dict = {}
    for i, g in enumerate(goals):
        if g is not None:
            groups.setdefault((tuple(g[0]), tuple(g[1])), []).append(i)
    proofs: list = [[] for _ in goals]
    for (lo, hi), at in groups.items():
        found = prove_all(T.on(lo, hi), [goals[i][2] for i in at], max_leaves,
                          [goals[i][3] for i in at])
        if found is None:
            return None
        for i, steps in zip(at, found):
            proofs[i] = steps
    return proofs


def _prove(i: int, goal, ops, max_leaves: int, how: str, shared: dict,
           hints: dict | None = None) -> list:
    """The proof steps of a disjunct (``_goal``). ``shared`` keeps the network in floating point for
    the next one."""
    from ._box_search import Boxes, prove
    from ._graph_backward import follow, only_inputs, search as split_neurons

    lo, hi, any_of, test = goal
    free = sum(a < b for a, b in zip(lo, hi))
    few = how == "inputs" or (how == "auto" and free <= FEW_INPUTS)
    if "graph" not in shared:
        shared["graph"] = Boxes(ops, lo, hi)
    S = shared["graph"].on(lo, hi)
    if free == 0:
        test(lo)
    _try_middle(S, any_of, test)
    if hints and few and only_inputs(hints):
        steps = prove(S, any_of, max_leaves, test, hints)
        if steps is None:
            raise ValueError(f"disjunct {i}: no proof found from the hints")
        return steps
    if hints:
        def rest(T, tree):
            try:
                steps = split_neurons(ops, T.lo, T.hi, [], any_of, max_leaves, test, graph=T,
                                      attack=False, hints=tree)
            except ValueError as err:
                if isinstance(err, OnnxVnnlibCounterexample) or free > FEW_INPUTS:
                    raise
                steps = None
            if steps is None and free <= FEW_INPUTS:
                steps = prove(T, any_of, max_leaves, test)
            if steps is None:
                raise ValueError(f"disjunct {i}: no proof found from the hints")
            return steps

        return follow(S, hints, rest)
    if few:
        steps = prove(S, any_of, max_leaves, test)
        if steps is not None:
            return steps
        if how == "inputs":
            raise ValueError(f"disjunct {i}: no proof within {max_leaves} parts of the input box")
    try:
        steps = split_neurons(ops, lo, hi, [], any_of, max_leaves, test, graph=S)
    except OnnxVnnlibCounterexample:
        raise
    except ValueError as err:
        raise ValueError(f"disjunct {i}: {err}") from err
    if steps is None:
        raise ValueError(f"disjunct {i}: no proof found (it may be false by almost nothing, or a "
                         "softmax may need a smaller box)")
    return steps
