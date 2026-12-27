"""Bounds of the gap between an integer network and its original, in floating point (needs numpy;
scipy keeps large sparse layers small): the search behind ``quantized-net-gap`` with ``nodes``.

It makes the joint graph of the two networks as ``QuantGapGraph.Plan`` of the checker does, and
bounds the difference of the two by linear forms as ``GraphFast`` does with twins. Nothing here is
trusted: the checker makes the graph and computes every bound again.
"""

from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from ._graph_backward import Graph, _matrix, _times
from .neural_net_int_graph import requantize

#: The names this module exports: none, it serves quantized_graph_gap_certificate.
__all__ = []

#: Rows bounded together, to keep the memory small.
ROWS = 1024
#: Below this size of the weights, the sums of an integer network are exact in ``binary64``.
SMALL_WEIGHT = 2 ** 31


def law_slope(law, p):
    """``Law.slope``: the real factor of a law with the parameters ``p``."""
    if "divisor" in p:
        return 1.0 / p["divisor"]
    if "shift" in p:
        return float(p["multiplier"] * Fraction(2) ** (p["shift"] - 31))
    return float(Fraction(p["multiplier"]))


def law_error(law, p, top):
    """``Law.err`` over the denominator of the factor, for sums of at most ``top`` in size."""
    if "divisor" in p:
        return (p["divisor"] // 2) / p["divisor"]
    if "shift" in p:
        r = max(-p["shift"], 0)
        return 0.5 if "single" in law else ((1 << r) // 2) / (1 << r) + 0.5 / (1 << r)
    if law == "onnx-qlinear-10":
        den = Fraction(p["multiplier"]).denominator
        return (den // 2) / den
    m, u, eta = float(Fraction(p["multiplier"])), 2.0 ** -24, 2.0 ** -150
    e = u * top + eta
    return 0.5 + e * m + u * (top + e) * m + eta


class Joint:
    """The joint graph. A node is ``("affine", s, W, b, err)``, ``("relu", s)``, ``("add", p, q)``
    or ``("max", s, groups)``; ``twin`` gives the twin of a node."""

    def __init__(self, iops, ref, tensors, quant, lo, hi):
        self.iops, self.ref = iops, ref
        self.lo, self.hi = (np.array([float(v) for v in side]) for side in (lo, hi))
        self.s, self.z, self.e, self.qlo, self.qhi = (float(quant[0]), quant[1], float(quant[2]),
                                                      *quant[3:])
        self.ops: list = []
        self.size = [len(lo)]
        self.twin: dict = {}
        self.mats: dict = {}
        self._boxes(quant, lo, hi)
        self._make(tensors)

    def _boxes(self, quant, lo, hi):
        """The boxes of the integer nodes, exactly those of the checker: which clamps may cut
        something decides what the graph looks like."""
        s, z, e, qlo, qhi = quant
        self.inside = ([math.ceil(z + Fraction(v) / Fraction(s) - Fraction(e)) for v in lo],
                       [math.floor(z + Fraction(v) / Fraction(s) + Fraction(e)) for v in hi])
        box = [tuple([max(qlo, min(qhi, v)) for v in side] for side in self.inside)]
        for i, op in enumerate(self.iops):
            l, u = box[op[1]]
            if op[0] == "lin":
                W = self.mats[i] = _matrix(op[3], len(l))
                if max(max((abs(w) for _, w in row), default=0) for row in op[3]) < SMALL_WEIGHT:
                    c, r = (np.array(u, float) + l) / 2 - op[2], (np.array(u, float) - l) / 2
                    m, w = W @ c + np.array(op[4], float), abs(W) @ r
                    box.append(([int(v) for v in m - w], [int(v) for v in m + w]))
                    continue
                ends = [[sorted((w * (l[j] - op[2]), w * (u[j] - op[2]))) for j, w in row]
                        for row in op[3]]
                box.append(tuple([b + sum(t[k] for t in row) for row, b in zip(ends, op[4])]
                                 for k in (0, 1)))
            elif op[0] == "add":
                box.append(tuple([p + q for p, q in zip(v, w)]
                                 for v, w in zip((l, u), box[op[2]])))
            elif op[0] == "pool":
                box.append(tuple([max(v[j] for j in g) for g in op[2]] for v in (l, u)))
            elif op[0] == "requant":
                box.append(tuple([op[4] + requantize(op[2], v, **p) for v, p in zip(side, op[3])]
                                 for side in (l, u)))
            else:
                box.append(tuple([max(op[2], min(op[3], v)) for v in side] for side in (l, u)))
        self.ibox = box

    # -- making the graph ---------------------------------------------------------------------

    def put(self, op, n, twin=None):
        self.ops.append(op)
        self.size.append(n)
        if twin is not None:
            self.twin[len(self.ops)] = twin
        return len(self.ops)

    def diag(self, p, a, b, err=None, twin=None):
        """``a x + b`` of node ``p``."""
        n = self.size[p]
        W = _matrix([[(j, v)] for j, v in enumerate(np.broadcast_to(a, n))], n)
        return self.put(("affine", p, W, np.broadcast_to(b, n).astype(float), err), n, twin)

    def through(self, i, sigma, tau, err=None, twin=None):
        """``sigma v_i + tau`` from the input of the affine map that gives integer node ``i``."""
        _, src, zl, rows, b, _ = self.iops[i - 1]
        p, s, z = self.tens[src]
        W, n = self.mats[i - 1], len(rows)
        sigma = np.broadcast_to(sigma, n).astype(float)
        total = np.array([float(sum(w for _, w in row)) for row in rows])
        bias = sigma * (np.array([float(v) for v in b]) + (z - zl) * total) + tau
        if hasattr(W, "tocsr"):
            from scipy.sparse import diags
            W = (diags(sigma / s) @ W).tocsr()
        else:
            W = W * (sigma / s)[:, None]
        return self.put(("affine", p, W, bias, err), n, twin)

    def ref_up_to(self, r):
        for i in range(len(self.rat) - 1, r):
            op = self.ref[i]
            p = self.rat[op[1]]
            if op[0] == "add":
                a = self.diag(p, 1.0, 0.0)
                b = self.diag(self.rat[op[2]], 1.0, 0.0)
                t = self.put(("add", a, b), self.size[a])
                self.sums[i + 1] = (a, b, t)
                self.rat.append(self.diag(t, 1.0, 0.0))
                continue
            if op[0] == "affine":
                b = np.array([float(v) for v in op[3]])
                n = self.put(("affine", p, _matrix(op[2], self.size[p]), b, None), len(b))
            elif op[0] == "relu":
                n = self.put(("relu", p), self.size[p])
            elif op[0] == "max":
                n = self.put(("max", p, [list(g) for g in op[2]]), len(op[2]))
            else:
                raise ValueError(f"reference: no bounds here for the operation {op[0]!r}")
            self.rat.append(n)

    def near(self, i, s, z, twin, parts):
        """``Plan.near``: integer node ``i``, or the input before its clamp (``i`` None)."""
        if i is None:
            # it reads the input as its twin does, so that they differ by the error only
            return self.diag(0, 1.0, 0.0, np.full(self.size[0], s * self.e), twin)
        op = self.iops[i - 1]
        if op[0] == "requant":
            c = op[1]
            slope = np.array([law_slope(op[2], p) for p in op[3]])
            top = [max(abs(a), abs(b)) for a, b in zip(*self.ibox[c])]
            memo = {}
            err = abs(s) * np.array([
                memo.setdefault((tuple(p.values()), t), law_error(op[2], p, t))
                for p, t in zip(op[3], top)])
            if self.iops[c - 1][0] == "lin":
                return self.through(c, s * slope, s * (op[4] - z), err, twin)
            q = self.near(c, s * slope[0], 0, parts and parts[2], parts)
            return self.diag(q, slope / slope[0], s * (op[4] - z), err, twin)
        if op[0] == "lin":
            return self.through(i, s, -s * z, None, twin)
        if op[0] == "add":
            a = self.near(op[1], s, 0, parts and parts[0], None)
            b = self.near(op[2], s, z, parts and parts[1], None)
            return self.put(("add", a, b), self.size[a], twin)
        if op[0] == "pool":
            groups = [list(g) for g in op[2]]
            return self.put(("max", self.tens[op[1]][0], groups), len(groups), twin)
        p, s0, z0 = self.tens[i]
        return self.diag(p, s / s0, s * (z0 - z), None, twin)

    def capped(self, r):
        """``Plan.capped``."""
        def op(i):
            return self.ref[i - 1] if i else ("none",)

        def flips(o):
            return o[0] == "affine" and all(row == [(j, -1)] for j, row in enumerate(o[2]))
        out = [r]
        for want in ("affine", "relu", "affine", "relu"):
            o = op(out[-1])
            if o[0] != want or (want == "affine" and not flips(o)):
                return None
            out.append(o[1])
        return out[4], out[3], out[2], out[1]

    def clamp(self, i, src, lo, hi, box, s, z, r):
        """``Plan.clampNode``: integer node ``i``, a clamp of ``src``."""
        n, rat = len(box[0]), self.rat
        cut_hi, cut_lo = max(box[1]) > hi, min(box[0]) < lo

        def beyond(t, a, c, b):
            """Zeros, and ``b max(0, a (v - c))``, their twin."""
            p = self.put(("relu", self.diag(t, a, a * s * (z - c))), n)
            # the zeros read the same node, so that the difference is a multiple of it
            zero = self.put(("affine", p, _matrix([[]] * n, n), np.zeros(n), None), n)
            return zero, self.diag(p, b, 0.0, None, zero)

        def add(p, zc):
            rat[r] = self.put(("add", rat[r], zc[0]), n)
            return self.put(("add", p, zc[1]), n, rat[r])

        cap = self.capped(r) if r else None
        if z == lo and cap:
            y, u, v, w = cap
            t = self.near(src, s, z, rat[y], self.sums.get(y))
            p = self.put(("relu", t), n, rat[u])
            q = self.diag(p, -1.0, s * (hi - lo), None, rat[v])
            f = self.put(("relu", q), n, rat[w])
            return self.diag(f, -1.0, s * (hi - z), None, rat[r])
        if z == lo and r and self.ref[r - 1][0] == "relu":
            y = self.ref[r - 1][1]
            t = self.near(src, s, z, rat[y], self.sums.get(y))
            p = self.put(("relu", t), n, rat[r])
            if not cut_hi:
                return p
            return add(p, beyond(t, 1.0, hi, -1.0))
        t = self.near(src, s, z, rat[r], self.sums.get(r))
        if not cut_hi and not cut_lo:
            return t
        g = add(t, beyond(t, 1.0, hi, -1.0))
        return add(g, beyond(t, -1.0, lo, 1.0))

    def _make(self, tensors):
        self.sums: dict = {}
        self.rat = [self.diag(0, 1.0, 0.0)]
        self.tens = {0: (self.clamp(0, None, self.qlo, self.qhi, self.inside, self.s, self.z, 0),
                         self.s, self.z)}
        for T in tensors:
            r, i, s, z = T["reference"], T["node"], float(Fraction(T["scale"])), T["zero"]
            self.ref_up_to(r)
            op = self.iops[i - 1]
            if op[0] == "clamp":
                n = self.clamp(i, op[1], op[2], op[3], self.ibox[op[1]], s, z, r)
            else:
                n = self.near(i, s, z, self.rat[r], self.sums.get(r))
            self.tens[i] = (n, s, z)
        self.ref_up_to(len(self.ref))
        self.ends = self.tens[len(self.iops)][0], self.rat[-1]

    # -- bounds -------------------------------------------------------------------------------

    def _own(self, i):
        """The box of node ``i`` from its operation."""
        op = self.ops[i - 1]
        l, u = self.low[op[1]], self.up[op[1]]
        if op[0] == "affine":
            c, r = (l + u) / 2, (u - l) / 2
            m, w = op[2] @ c + op[3], self.abs[i] @ r
            if op[4] is not None:
                w = w + op[4]
            return m - w, m + w
        if op[0] == "relu":
            return np.maximum(l, 0), np.maximum(u, 0)
        if op[0] == "add":
            return l + self.low[op[2]], u + self.up[op[2]]
        return tuple(np.array([v[g].max() for g in op[2]]) for v in (l, u))

    @staticmethod
    def _relu(l, u):
        """Slopes below and above a ReLU, and the constant above."""
        un = (l < 0) & (u > 0)
        top = np.where(un, u / np.where(un, u - l, 1.0), (l >= 0) * 1.0)
        return np.where(un, (-l < u) * 1.0, top), top, np.where(un, -top * l, 0.0)

    def back(self, form):
        """Lower bounds of linear forms: coefficients of nodes ``("n", i)`` and of differences from
        twins ``("d", i)``, a row for each."""
        form = dict(form)
        m = len(next(iter(form.values())))
        c = np.zeros(m)

        def give(key, A):
            form[key] = form[key] + A if key in form else A

        def box(A, l, u):
            return np.maximum(A, 0) @ l + np.minimum(A, 0) @ u

        for i in range(max(k[1] for k in form), -1, -1):
            A, s = form.pop(("n", i), None), self.twin.get(i)
            if A is not None:
                if i == 0:
                    c = c + box(A, self.lo, self.hi)
                elif s is not None:
                    give(("n", s), A)
                    give(("d", i), A)
                else:
                    op = self.ops[i - 1]
                    if op[0] == "affine":
                        c = c + A @ op[3]
                        if op[4] is not None:
                            c = c - np.abs(A) @ op[4]
                        give(("n", op[1]), _times(A, op[2]))
                    elif op[0] == "add":
                        give(("n", op[1]), A)
                        give(("n", op[2]), A)
                    elif op[0] == "relu":
                        a, b, k = self._relu(self.low[op[1]], self.up[op[1]])
                        P, N = np.maximum(A, 0), np.minimum(A, 0)
                        c = c + N @ k
                        give(("n", op[1]), P * a + N * b)
                    else:
                        c = c + self._max(A, op, give)
            D = form.pop(("d", i), None)
            if D is None:
                continue
            op, tw = self.ops[i - 1], self.ops[s - 1]
            kind = self.kind.get(i)
            if kind == "affine":
                dW, db = self.less[i]
                e = sum((v for v in (op[4], tw[4]) if v is not None), np.zeros(self.size[i]))
                c = c + D @ db - np.abs(D) @ e
                give(("n", tw[1]), _times(D, dW))
                if op[1] != tw[1]:
                    give(("d", op[1]), _times(D, op[2]))
            elif kind == "add":
                for a, b in zip(op[1:3], tw[1:3]):
                    if a != b:
                        give(("d", a), D)
            elif kind == "relu":
                a, b, k, h = self._less_relu(op[1], tw[1])
                P, N = np.maximum(D, 0), np.minimum(D, 0)
                c = c + N @ k + P @ h
                give(("d", op[1]), P * a + N * b)
            else:
                c = c + box(D, self.dlow[i], self.dup[i])
        return c

    def _max(self, A, op, give):
        l, u = self.low[op[1]], self.up[op[1]]
        B, c = np.zeros((len(A), len(l))), np.zeros(len(A))
        for k, g in enumerate(op[2]):
            lg, ug = l[g], u[g]
            j = int(lg.argmax())
            wins = all(q == j or ug[q] <= lg[j] for q in range(len(g)))
            P, N = np.maximum(A[:, k], 0), np.minimum(A[:, k], 0)
            B[:, g[j]] += A[:, k] if wins else P
            if not wins:
                w = Graph.weights(lg, ug)
                val, _, _ = Graph.max_const(N, np.broadcast_to(w, (len(A), len(g))), lg, ug)
                c += np.where(N < 0, val, 0.0)
                np.add.at(B, (slice(None), g), N[:, None] * w)
        give(("n", op[1]), B)
        return c

    def _less_relu(self, a, b):
        """``lessCells`` for ReLUs of the nodes ``a`` and its twin ``b``: slopes below and above the
        difference, the constant above and the one below."""
        l, u = self.dlow[a], self.dup[a]
        on = (self.low[a] >= 0) & (self.low[b] >= 0)
        off = (self.up[a] <= 0) & (self.up[b] <= 0)
        _, up, k = self._relu(l, u)
        _, dn, h = self._relu(-u, -l)
        return (np.where(on, 1.0, np.where(off, 0.0, dn)),
                np.where(on, 1.0, np.where(off, 0.0, up)),
                np.where(on | off, 0.0, k), np.where(on | off, 0.0, -h))

    def _sweep(self, key, js):
        """Ranges of the entries ``js`` of a node or of a difference."""
        n = self.size[key[1]]
        lo, hi = np.empty(len(js)), np.empty(len(js))
        for k in range(0, len(js), ROWS):
            J = js[k:k + ROWS]
            U = np.zeros((2 * len(J), n))
            U[np.arange(len(J)), J] = 1
            U[len(J) + np.arange(len(J)), J] = -1
            v = self.back({key: U})
            lo[k:k + ROWS], hi[k:k + ROWS] = v[:len(J)], -v[len(J):]
        return lo, hi

    def _narrow(self, low, up, i, js, r):
        low[i], up[i] = low[i].copy(), up[i].copy()
        low[i][js] = np.maximum(low[i][js], r[0])
        up[i][js] = np.minimum(up[i][js], r[1])

    def ranges(self):
        """The boxes of the nodes and of the differences, as ``GraphFast.rangesFast`` finds
        them."""
        self.abs = {i + 1: abs(op[2]) for i, op in enumerate(self.ops) if op[0] == "affine"}
        self.low, self.up = [self.lo], [self.hi]
        self.dlow: dict = {}
        self.dup: dict = {}
        self.kind: dict = {}
        self.less: dict = {}
        N = len(self.ops)
        for i in range(1, N + 1):
            l, u = self._own(i)
            self.low.append(l)
            self.up.append(u)
        read = {op[1] for op in self.ops if op[0] == "relu"}
        pooled = {op[1] for op in self.ops if op[0] == "max"}
        for i in range(1, N + 1):
            l, u = self._own(i)
            self.low[i], self.up[i] = np.maximum(self.low[i], l), np.minimum(self.up[i], u)
            op, s = self.ops[i - 1], self.twin.get(i)
            if s is not None:
                self._difference(i, s)
                if i in read:
                    js = np.nonzero(~((self.low[i] >= 0) & (self.low[s] >= 0))
                                    & ~((self.up[i] <= 0) & (self.up[s] <= 0)))[0]
                    if len(js) and op[0] in ("affine", "add"):
                        self._narrow(self.dlow, self.dup, i, js, self._sweep(("d", i), js))
            if op[0] not in ("affine", "add"):
                continue
            if i in pooled:
                js = np.arange(self.size[i])
            elif i in read:
                js = np.nonzero((self.low[i] < 0) & (self.up[i] > 0))[0]
            else:
                continue
            if op[0] == "affine" and op[1] == 0:
                continue
            if s is not None:
                r = self.low[s][js] + self.dlow[i][js], self.up[s][js] + self.dup[i][js]
            else:
                r = self._sweep(("n", i), js)
            self._narrow(self.low, self.up, i, js, r)

    def _difference(self, i, s):
        op, tw = self.ops[i - 1], self.ops[s - 1]
        l, u = self.low[i] - self.up[s], self.up[i] - self.low[s]

        def same(a, b):
            return a == b or self.twin.get(a) == b

        if op[0] == tw[0] == "affine" and same(op[1], tw[1]):
            self.kind[i], self.less[i] = "affine", (op[2] - tw[2], op[3] - tw[3])
        elif op[0] == tw[0] == "add" and same(op[1], tw[1]) and same(op[2], tw[2]):
            self.kind[i] = "add"
        elif op[0] == tw[0] == "relu" and self.twin.get(op[1]) == tw[1]:
            self.kind[i] = "relu"
            l = np.maximum(l, np.minimum(self.dlow[op[1]], 0))
            u = np.minimum(u, np.maximum(self.dup[op[1]], 0))
        self.dlow[i], self.dup[i] = l, u

    def gains(self, pairs):
        """Upper bounds of ``c · (u − y)``, with ``u`` the outputs of the integer network and ``y``
        those of the original, for the rows ``c``."""
        a, b = self.ends
        C = np.array(pairs, float)
        return -self.back({("n", a): -C, ("n", b): C})
