"""Backward linear bounds of integer networks, in floating point (needs numpy; scipy keeps large
sparse layers small): the search behind ``quantized-graph-proof``.

A linear form in the output is carried back to the input, as the checker does
(``IntGraph.goBack``): an affine map gives its rows, a requantisation is a line with an error, a clamp
is replaced by a line below it, a maximum by one of its entries or by its bound. The slopes of the
clamps, and the use of the splits, are improved by going up the gradient of the bound. Nothing here
is trusted: the checker computes every bound again, in integers.
"""

from __future__ import annotations

from fractions import Fraction

import numpy as np

from .neural_net_int_graph import FLOAT32_LAWS

#: The names this module exports: none, it serves quantized_graph_proof_certificate.
__all__ = []

#: What a bound must leave above the least that proves a claim, in units of the output: far above
#: the rounding of this module and of the checker's coefficients.
MARGIN = 1e-3
#: Steps up the gradient at a leaf (Adam), their first length (as a part of the range of a slope) and
#: what it is multiplied by at each step; the two averages of Adam.
STEPS, RATE, DECAY, BETA1, BETA2 = 24, 0.25, 0.93, 0.9, 0.99
#: Random inputs, and ends of the box taken at random, tried against the claims before the search.
SAMPLES = 256
#: Sweeps of the local search for a counterexample from the most promising inputs, and their number.
SWEEPS, STARTS = 3, 4
#: The significant bits kept of a slope in a certificate.
SLOPE_BITS = 12
#: The seed of the random inputs.
SEED = 1


def _matrix(rows, n):
    """A matrix from sparse rows: sparse when scipy is installed."""
    i = [k for k, row in enumerate(rows) for _ in row]
    j = [p[0] for row in rows for p in row]
    v = [float(p[1]) for row in rows for p in row]
    try:
        from scipy.sparse import csr_matrix
    except ImportError:
        W = np.zeros((len(rows), n))
        np.add.at(W, (np.array(i, int), np.array(j, int)), v)
        return W
    return csr_matrix((v, (i, j)), shape=(len(rows), n))


def _times(A, W):
    """``A @ W`` for a dense ``A``, dense."""
    return np.asarray((W.T @ A.T).T)


class _Law:
    """The laws of a requantisation, one per entry, on arrays."""

    def __init__(self, law, params):
        self.law = law
        if law == "litert-average-2.18":
            self.n = np.array([p["divisor"] for p in params], dtype=np.int64)
            self.mu, half = 1.0 / self.n, (self.n // 2) / self.n
            self.fixed_err = half
        elif "multiplier" in params[0] and "shift" in params[0]:
            self.M = np.array([int(p["multiplier"]) for p in params], dtype=np.int64)
            s = np.array([p["shift"] for p in params], dtype=np.int64)
            self.left, self.right = np.maximum(s, 0), np.maximum(-s, 0)
            self.total = 31 - s
            self.mu = self.M * np.exp2(s - 31.0)
            self.fixed_err = np.full(len(params), 0.5)
            if "double" in law:
                self.fixed_err = np.where(self.right > 0, 0.5, 0.0) + np.exp2(-1.0 - self.right)
        else:
            m = [Fraction(p["multiplier"]) for p in params]
            self.mu = np.array([float(v) for v in m])
            self.p = np.array([2 * v.numerator for v in m], dtype=object)
            self.q = np.array([v.denominator for v in m], dtype=object)
            self.fixed_err = np.full(len(m), 0.5)

    def run(self, x):
        """The results for accumulators ``x`` (floats that hold integers)."""
        if self.law in FLOAT32_LAWS:
            return np.rint(x.astype(np.float32) * self.mu.astype(np.float32)).astype(float)
        if self.law == "onnx-qlinear-10":
            t = np.vectorize(int, otypes=[object])(x) * self.p + self.q
            r, rem = t // (2 * self.q), t % (2 * self.q)
            return (r - ((rem == 0) & (r % 2 == 1))).astype(float)
        x = x.astype(np.int64)
        if self.law == "litert-average-2.18":
            return (np.sign(x) * ((np.abs(x) + self.n // 2) // self.n)).astype(float)
        if "single" in self.law:
            return ((x * self.M + (1 << (self.total - 1))) >> self.total).astype(float)
        high = ((x << self.left) * self.M + (1 << 30)) >> 31
        mask = (1 << self.right) - 1
        return ((high >> self.right) +
                ((high & mask) > (mask >> 1) + (high < 0))).astype(float)

    def err(self, size):
        """A bound on ``|run(x) − mu x|`` for ``|x| ≤ size``."""
        if self.law in FLOAT32_LAWS:
            return self.fixed_err + self.mu * size * 2.0 ** -23 * (1 + 2.0 ** -20)
        return self.fixed_err


def _clip(lo, hi, x):
    return np.maximum(lo, np.minimum(hi, x))


class Graph:
    """An integer network, with its boxes and its backward bounds in floating point."""

    def __init__(self, ops, lo, hi):
        self.ops, self.lo, self.hi = [], np.array(lo, float), np.array(hi, float)
        sizes = [len(lo)]
        for op in ops:
            kind = op[0]
            if kind == "lin":
                _, src, z, rows, bias, _ = op
                W = _matrix(rows, sizes[src])
                b = np.array([float(v) for v in bias]) - z * np.asarray(W.sum(axis=1)).ravel()
                self.ops.append((kind, src, W, b, abs(W)))
                sizes.append(len(rows))
            elif kind == "pool":
                self.ops.append((kind, op[1], [np.array(g) for g in op[2]]))
                sizes.append(len(op[2]))
            elif kind == "requant":
                self.ops.append((kind, op[1], _Law(op[2], op[3]), float(op[4])))
                sizes.append(sizes[op[1]])
            else:
                self.ops.append(op)
                sizes.append(sizes[op[1]])
        self.sizes, self.top = sizes, len(ops)
        self.read = {}                 # the clamps that read each node
        for i, op in enumerate(self.ops):
            if op[0] == "clamp":
                self.read.setdefault(op[1], []).append((float(op[2]), float(op[3])))

    # -- forward -------------------------------------------------------------------------------

    def step(self, op, bs):
        """The box of an operation's output."""
        l, u = bs[op[1]]
        if op[0] == "lin":
            mid, rad = (l + u) / 2, (u - l) / 2
            c, r = op[2] @ mid + op[3], op[4] @ rad
            return np.rint(c - r), np.rint(c + r)
        if op[0] == "add":
            l2, u2 = bs[op[2]]
            return l + l2, u + u2
        if op[0] == "pool":
            return (np.array([l[g].max() for g in op[2]]), np.array([u[g].max() for g in op[2]]))
        if op[0] == "requant":
            return op[3] + op[2].run(l), op[3] + op[2].run(u)
        return _clip(op[2], op[3], l), _clip(op[2], op[3], u)

    def forward(self):
        """The boxes of all the nodes."""
        bs = [(self.lo, self.hi)]
        for op in self.ops:
            bs.append(self.step(op, bs))
        return bs

    def again(self, bs, i):
        """The box of node ``i + 1`` cut by what its operation gives."""
        l, u = self.step(self.ops[i], bs)
        bs[i + 1] = (np.maximum(bs[i + 1][0], l), np.minimum(bs[i + 1][1], u))

    def run(self, X):
        """The outputs for the rows of ``X``."""
        vals = [np.asarray(X, float)]
        for op in self.ops:
            v = vals[op[1]]
            if op[0] == "lin":
                y = np.asarray((op[2] @ v.T).T) + op[3]
            elif op[0] == "add":
                y = v + vals[op[2]]
            elif op[0] == "pool":
                y = np.stack([v[:, g].max(1) for g in op[2]], 1)
            elif op[0] == "requant":
                y = op[3] + op[2].run(v)
            else:
                y = _clip(op[2], op[3], v)
            vals.append(y)
        return vals[-1]

    def wanted(self, bs, i):
        """The entries of node ``i`` that ``ranges`` narrows."""
        if i not in self.read:
            return np.zeros(0, int)
        op = self.ops[i - 1]
        if op[0] == "lin" and op[1] == 0:
            return np.zeros(0, int)
        if op[0] == "requant" and op[1] > 0:
            before = self.ops[op[1] - 1]
            if before[0] == "lin" and before[1] == 0:
                return np.zeros(0, int)
        l, u = bs[i]
        want = np.zeros(len(l), bool)
        for lo, hi in self.read[i]:
            want |= ((l < lo) & (lo < u)) | ((l < hi) & (hi < u))
        return np.nonzero(want)[0]

    def ranges(self, bs):
        """The boxes narrowed node by node, as the checker's ``ranges``."""
        bs = list(bs)
        for i in range(self.top):
            self.again(bs, i)
            js = self.wanted(bs, i + 1)
            if len(js):
                E = np.zeros((len(js), self.sizes[i + 1]))
                E[np.arange(len(js)), js] = 1
                low = self.back(i + 1, E, 0.0, bs)[0]
                up = -self.back(i + 1, -E, 0.0, bs)[0]
                l, u = bs[i + 1][0].copy(), bs[i + 1][1].copy()
                l[js] = np.maximum(l[js], np.ceil(low - MARGIN))
                u[js] = np.minimum(u[js], np.floor(up + MARGIN))
                bs[i + 1] = (l, u)
        return bs

    # -- backward ------------------------------------------------------------------------------

    def back(self, node, C, c, bs, part=None, take=None, tape=None, pick=None):
        """Lower bounds of ``c + C · (node)``, a row of ``C`` each. ``part[i]``: for the clamp ``i``,
        the slopes as parts of the coefficients, for those at least 0 and those below (the checker's
        own where there are none). ``pick[i]``: for the maximum ``i``, the entry of the input to use for each output (its
        greatest value if the coefficient is below 0), or -1. ``take[i]``: parts of the coefficients of node ``i`` bounded by its box. ``tape``
        records what the gradient needs."""
        T = [None] * (node + 1)
        T[node] = C
        c = np.zeros(len(C)) + c

        def add(s, A):
            T[s] = A if T[s] is None else T[s] + A

        for i in range(node - 1, -1, -1):
            A = T[i + 1]
            if A is None:
                continue
            if take is not None and i + 1 in take:
                t = take[i + 1]
                l, u = bs[i + 1]
                c = c + np.minimum(t * l, t * u).sum(1)
                A = A - t
            op = self.ops[i]
            rec = {"A": A}
            if op[0] == "lin":
                c = c + A @ op[3]
                add(op[1], _times(A, op[2]))
            elif op[0] == "add":
                add(op[1], A)
                add(op[2], A)
            elif op[0] == "pool":
                k, D, at = self._pool_back(op, A, *bs[op[1]],
                                           None if pick is None else pick.get(i))
                c = c + k
                rec["at"] = at
                add(op[1], D)
            elif op[0] == "requant":
                l, u = bs[op[1]]
                fl, fu = op[2].run(l), op[2].run(u)
                same = fl == fu
                err = op[2].err(np.maximum(abs(l), abs(u)))
                c = c + np.where(same, A * (op[3] + fl), A * op[3] - abs(A) * err).sum(1)
                rec.update(same=same, fl=fl, err=err)
                add(op[1], np.where(same, 0.0, A * op[2].mu))
            else:
                k, D, t = self._clamp_back(op, A, *bs[op[1]],
                                           None if part is None else part.get(i))
                c = c + k.sum(1)
                rec.update(t=t, D=D, k=k)
                add(op[1], D)
            if tape is not None:
                tape[i] = rec
            T[i + 1] = None
        A = T[0] if T[0] is not None else np.zeros((len(C), self.sizes[0]))
        l, u = bs[0]
        return c + np.where(A >= 0, A * l, A * u).sum(1), np.where(A >= 0, l, u)

    @staticmethod
    def _sides(op, l, u):
        """For a clamp over ``[l, u]``, the slope of the steeper side of the hull of its graph, below
        it and above it, and whether the other side, of slope 0, is there: every line that is worth
        using has a slope between the two."""
        lo, hi = float(op[2]), float(op[3])
        p, q = np.maximum(l, lo), np.minimum(u, hi)
        cut = q > p
        with np.errstate(divide="ignore", invalid="ignore"):
            below, above = np.where(cut, (q - p) / (u - p), 0), np.where(cut, (q - p) / (q - l), 0)
        return (below, cut & (l < lo)), (above, cut & (hi < u))

    def _clamp_back(self, op, A, l, u, part):
        """Constants, slopes, and where each difference is least, for a clamp. ``part``: the slopes,
        as parts of the coefficients, for those at least 0 and those below."""
        lo, hi = float(op[2]), float(op[3])
        if part is None:
            (below, f0), (above, f1) = self._sides(op, l, u)
            part = (np.where(f0 & (u - lo < lo - l), 0.0, below),
                    np.where(f1 & (hi - l < u - hi), 0.0, above))
        D = np.where(A >= 0, part[0], part[1]) * A
        pts = np.stack([l, u, _clip(l, np.maximum(l, u), np.minimum(u, lo)),
                        _clip(l, np.maximum(l, u), np.minimum(u, hi))])
        vals = A[None] * _clip(lo, hi, pts)[:, None] - D[None] * pts[:, None]
        w = vals.argmin(0)
        return np.take_along_axis(vals, w[None], 0)[0], D, pts[w, np.arange(len(l))[None]]

    def _pool_back(self, op, A, l, u, pick):
        """A constant, slopes, and for each output the entry in its place (-1: none) and its greatest
        value, for a maximum."""
        c = np.zeros(len(A))
        D = np.zeros((len(A), len(l)))
        at, entry = np.zeros(A.shape), np.full(A.shape, -1)
        for k, g in enumerate(op[2]):
            a = A[:, k]
            j = g[l[g].argmax()]
            others = g[g != j]
            if len(others) == 0 or (u[others] <= l[j]).all():
                D[:, j] += a
                entry[:, k] = j
                continue
            up, given = a >= 0, pick is not None and pick[k] >= 0
            j = pick[k] if given else j
            D[up, j] += a[up]
            at[:, k], entry[up, k] = u[g].max(), j
            if given:
                c[~up] += a[~up] * u[g].max()
            elif (~up).any():
                w = self._weights(l[g], u[g])
                ds = a[~up][:, None] * w
                low = np.minimum(-ds * l[g], -ds * u[g])
                rest = a[~up][:, None] - ds
                v = low.sum(1, keepdims=True) - low + np.minimum(rest * l[g], rest * u[g])
                c[~up] += v.min(1)
                D[np.ix_(np.nonzero(~up)[0], g)] += ds
        return c, D, (entry, at)

    @staticmethod
    def _weights(l, u):
        """``maxWeights`` of the checker."""
        w = np.zeros(len(l))
        w[0], L, U = 1.0, l[0], u[0]
        for j in range(1, len(l)):
            if U <= l[j]:
                w[:j], w[j], L, U = 0.0, 1.0, l[j], u[j]
            elif u[j] > L:
                s = (u[j] - L) / ((u[j] - L) + (U - l[j]))
                w[:j] *= 1 - s
                w[j], L, U = s, max(L, l[j]), max(U, u[j])
        return w

    def primal(self, x, tape, bs, take=None):
        """The gradient of the bounds of ``back`` with respect to the coefficients of each node: the
        values that the nodes take where the bound is reached."""
        vals = [x]
        for i, op in enumerate(self.ops):
            rec, v = tape.get(i), vals[op[1]]
            if rec is None:            # no coefficient: any value will do
                vals.append(np.broadcast_to(bs[i + 1][0], (len(x), self.sizes[i + 1])))
                continue
            A = rec["A"]
            if op[0] == "lin":
                y = np.asarray((op[2] @ v.T).T) + op[3]
            elif op[0] == "add":
                y = v + vals[op[2]]
            elif op[0] == "pool":
                (entry, at), rows = rec["at"], np.arange(len(x))[:, None]
                y = np.where(entry >= 0, v[rows, entry], at)
            elif op[0] == "requant":
                y = np.where(rec["same"], op[3] + rec["fl"],
                             op[2].mu * v + op[3] - np.sign(A) * rec["err"])
            else:
                with np.errstate(divide="ignore", invalid="ignore"):
                    r = np.where(A != 0, rec["D"] / A, 0.0)
                y = _clip(op[2], op[3], rec["t"]) + r * (v - rec["t"])
            vals.append(y)
        return vals


class Search:
    """A proof tree for clauses over the box of a graph."""

    def __init__(self, graph, clauses, max_leaves, test):
        self.G, self.max_leaves, self.test, self.leaves = graph, max_leaves, test, 0
        self.clauses = clauses
        n = graph.sizes[-1]
        self.C = [np.array([c for c, _ in cl], float).reshape(len(cl), n) for cl in clauses]
        self.d = [np.array([d for _, d in cl], float) for cl in clauses]

    # -- counterexamples -----------------------------------------------------------------------

    def attack(self, X):
        """Try the rows of ``X``: exactly, if one looks like a counterexample. How far each input is
        from one (the least, over the clauses, of the most that an inequality holds by)."""
        Y = self.G.run(X)
        room = np.min([(d - Y @ C.T).max(1) for C, d in zip(self.C, self.d)], 0)
        for k in np.nonzero(room < 0)[0]:
            self.test([int(v) for v in X[k]])
        return room

    def first_attack(self):
        """Random inputs, then a local search that moves one entry at a time to an end."""
        G, gen = self.G, np.random.default_rng(SEED)
        n = len(G.lo)
        X = np.floor(gen.uniform(G.lo, G.hi + 1, (SAMPLES, n)))
        ends = np.where(gen.random((SAMPLES, n)) < 0.5, G.lo, G.hi)
        X = np.concatenate([X, ends, G.lo[None], G.hi[None]])
        room = self.attack(X)
        for k in np.argsort(room)[:STARTS]:
            x, best = X[k].copy(), room[k]
            for _ in range(SWEEPS):
                moved = False
                for e in (G.lo, G.hi):
                    Z = np.repeat(x[None], n, 0)
                    Z[np.arange(n), np.arange(n)] = e
                    r = self.attack(Z)
                    good = r < best        # all the moves that help, if they help together
                    if good.any():
                        z = np.where(good, e, x)
                        rz = self.attack(z[None])[0]
                        one = Z[r.argmin()]
                        x, best = (z, rz) if rz < r.min() else (one, r.min())
                        moved = True
                if not moved:
                    break

    # -- a leaf --------------------------------------------------------------------------------

    def _form(self, q, w):
        """The form of a clause with weights ``w``, and the bound it must exceed."""
        return -(w @ self.C[q])[None], float(w @ self.d[q]), -float(w.sum())

    def close(self, bs, q, cuts):
        """What a leaf needs for the clause ``q``: a dictionary for the certificate, or ``None``,
        with the best tape for the choice of a split."""
        G, m, best = self.G, len(self.C[q]), None
        tries = [np.ones(m)] + ([np.eye(m)[k] for k in range(m)] if m > 1 else [])
        for w in tries:
            C, c, need = self._form(q, w)
            tape: dict = {}
            low, x = G.back(G.top, C, c, bs, tape=tape)
            lit = {} if (w == 1).all() else {"weights": [int(v) for v in w]}
            if low[0] > need + MARGIN:
                return lit, None
            if best is None or low[0] - need > best[0]:
                best = (low[0] - need, tape, x, w, lit)
        self.attack(np.clip(best[2], G.lo, G.hi))
        found, tape, x = self.improve(bs, q, best[3], best[1], best[2], cuts)
        if found is not None:
            return {**best[4], **found}, None
        return None, (best[0], tape, x)

    def improve(self, bs, q, w, tape, x, cuts):
        """Better slopes for the clamps, and parts of the coefficients at the nodes that the case has
        cut, by steps up the gradient."""
        G = self.G
        C, c, need = self._form(q, w)
        part, take, free, pick = {}, {}, {}, {}
        for i, op in enumerate(G.ops):
            if op[0] == "clamp" and i in tape:
                l, u = bs[op[1]]
                free[i] = G._sides(op, l, u)
                part[i] = tuple(np.where(f, top * (tape[i]["D"][0] != 0) * (g == (
                    tape[i]["A"][0] < 0)) + top / 2 * (g != (tape[i]["A"][0] < 0)), top)
                    for g, (top, f) in enumerate(free[i]))
        for i, j in cuts:
            if i > 0 and i - 1 in tape:
                take.setdefault(i, np.zeros((1, G.sizes[i])))
        mask = {i: np.zeros(G.sizes[i], bool) for i in take}
        for i, j in cuts:
            if i in mask:
                mask[i][j] = True
        size = {i: max(abs(tape[i - 1]["A"]).max(), 1e-9) for i in take}
        rate, best, room = RATE, (tape, x), -np.inf
        moments: dict = {}

        def step(key, g, t):
            m, v = moments.get(key, (0.0, 0.0))
            m, v = BETA1 * m + (1 - BETA1) * g, BETA2 * v + (1 - BETA2) * g * g
            moments[key] = (m, v)
            return m / (1 - BETA1 ** t) / (np.sqrt(v / (1 - BETA2 ** t)) + 1e-12)

        for t in range(1, STEPS + 1):
            vals = G.primal(x, tape, bs, take)
            for i in part:
                op, rec = G.ops[i], tape[i]
                g = (rec["A"] * (vals[op[1]] - rec["t"]))[0]
                neg = rec["A"][0] < 0
                part[i] = tuple(np.where(f, np.clip(a + rate * top * step(
                    ("part", i, k), np.where(f & (neg == k), g, 0.0), t), 0.0, top), a)
                    for k, (a, (top, f)) in enumerate(zip(part[i], free[i])))
            for i, op in enumerate(G.ops):
                if op[0] == "pool" and i in tape:
                    pick[i] = self.entries(op, tape[i]["A"][0], vals[op[1]][0], *bs[op[1]])
            for i in take:
                l, u = bs[i]
                v = vals[i]
                # at 0 the gradient is that of the side that the value lies beyond
                g = np.where(take[i] > 0, l - v, np.where(take[i] < 0, u - v,
                                                          np.maximum(l - v, 0) + np.minimum(u - v, 0)))
                take[i] = take[i] + rate * size[i] * step(
                    ("take", i), np.where(mask[i], g, 0.0), t)
            tape = {}
            low, x = G.back(G.top, C, c, bs, part, take, tape, pick)
            if low[0] > room:
                room, best = low[0], (tape, x)
            if low[0] > need + MARGIN:
                lit = self.literal(bs, C, c, need, part, take, free, pick)
                if lit is not None:
                    return lit, tape, x
            rate *= DECAY
        self.last = room
        return None, *best

    def entries(self, op, a, v, l, u):
        """For each maximum, the entry with the greatest value where the bound is reached, for a
        coefficient above 0; below 0, whether its greatest value is a better bound there than the
        line (then any entry). -1: what the checker does by itself."""
        out = np.full(len(a), -1)
        for k, g in enumerate(op[2]):
            j = g[l[g].argmax()]
            if a[k] == 0 or len(g) == 1 or (u[g[g != j]] <= l[j]).all():
                continue
            if a[k] > 0:
                best = g[v[g].argmax()]
                out[k] = best if v[best] > v[j] else -1
            else:
                c, D, _ = self.G._pool_back((None, None, [g]), a[k:k + 1, None], l, u, None)
                out[k] = 0 if c[0] + D[0] @ v < a[k] * u[g].max() else -1
        return out

    def literal(self, bs, C, c, need, part, take, free, pick):
        """The hints of a leaf, with short numbers, if they still prove it."""
        G = self.G

        def short(v):
            if v == 0:
                return Fraction(0)
            k = SLOPE_BITS - 1 - int(np.floor(np.log2(abs(v))))
            return Fraction(round(v * 2.0 ** k)) / Fraction(2) ** k

        def text(v):
            return v.numerator if v.denominator == 1 else f"{v.numerator}/{v.denominator}"

        slopes, parts, part2, take2 = [], [], {}, {}
        for i in take:
            js = np.nonzero(take[i][0])[0]
            ts = [short(v) for v in take[i][0][js]]
            take2[i] = np.zeros_like(take[i])
            take2[i][0, js] = [float(t) for t in ts]
            if len(js):
                parts.append({"node": i, "entries": [int(j) for j in js],
                              "values": [text(t) for t in ts]})
        # the slopes are for the coefficients that the short numbers give, from the output back
        for i in sorted(part, reverse=True):
            t2: dict = {}
            G.back(G.top, C, c, bs, {**part, **part2}, take2, t2, pick)
            A = t2[i]["A"][0]
            js = np.nonzero(np.where(A >= 0, free[i][0][1], free[i][1][1]) & (A != 0))[0]
            ds = [short((part[i][0] if A[j] >= 0 else part[i][1])[j] * A[j]) for j in js]
            new = part[i][0].copy(), part[i][1].copy()
            for j, d in zip(js, ds):
                new[0 if A[j] >= 0 else 1][j] = float(d) / A[j]
            part2[i] = new
            if len(js):
                slopes.append({"op": i, "entries": [int(j) for j in js],
                               "values": [text(d) for d in ds]})
        for i, js in pick.items():
            ks = np.nonzero(js >= 0)[0]
            if len(ks):
                slopes.append({"op": i, "entries": [int(k) for k in ks],
                               "values": [int(js[k]) for k in ks]})
        low, _ = G.back(G.top, C, c, bs, part2, take2, pick=pick)
        if low[0] <= need + MARGIN:
            return None
        out = {}
        if slopes:
            out["slopes"] = sorted(slopes, key=lambda h: h["op"])
        if parts:
            out["parts"] = parts
        return out

    # -- the tree ------------------------------------------------------------------------------

    def cut(self, bs, i, j, lo, hi):
        """The boxes of a case, and those after it computed again."""
        bs = list(bs)
        l, u = bs[i][0].copy(), bs[i][1].copy()
        l[j], u[j] = max(l[j], lo), min(u[j], hi)
        bs[i] = (l, u)
        for k in range(i, self.G.top):
            self.G.again(bs, k)
        return bs

    def choose(self, bs, tape, x):
        """Where to cut: the clamp whose line loses the most where the bound is reached, or an entry
        of the input."""
        G = self.G
        vals = G.primal(x, tape, bs)
        best = (0.0, None)
        for i, op in enumerate(G.ops):
            if op[0] != "clamp" or i not in tape:
                continue
            l, u = bs[op[1]]
            v = np.clip(vals[op[1]][0], l, u)
            rec = tape[i]
            loss = rec["A"][0] * _clip(op[2], op[3], v) - rec["D"][0] * v - rec["k"][0]
            for lim, at in ((op[2], op[2]), (op[3], op[3] - 1)):
                s = np.where((l < lim) & (lim < u), loss, 0.0)
                j = int(s.argmax())
                # of the two limits of one entry, the nearer to the value
                if s[j] > best[0] * (1 + 1e-9) or (
                        best[1] and best[1][:2] == (op[1], j) and s[j] == best[0]
                        and abs(v[j] - lim) < abs(v[j] - best[1][2])):
                    best = (s[j], (op[1], j, int(at)))
        if best[1] is not None and best[0] > 1e-6:
            return best[1]
        l, u = bs[0]
        if (u - l).max() <= 0:
            return None
        weight = np.zeros(len(l))
        for i, op in enumerate(G.ops):
            if op[1] == 0 and i in tape and op[0] == "lin":
                weight += abs(_times(tape[i]["A"], op[2])[0])
        j = int(((u - l) * (weight + 1e-12)).argmax())
        return 0, j, int(np.floor((l[j] + u[j]) / 2))

    def tree(self, bs, cuts):
        """The steps of a proof on given boxes, in preorder; ``None`` past ``max_leaves``."""
        if self.leaves >= self.max_leaves:
            return None
        if any((l > u).any() for l, u in bs):
            self.leaves += 1
            return [{"backward": [{} for _ in self.clauses]}]
        lits, worst = [], None
        for q in range(len(self.clauses)):
            lit, why = self.close(bs, q, cuts)
            if lit is None:
                worst = why
                break
            lits.append(lit)
        if worst is None:
            self.leaves += 1
            return [{"backward": lits}]
        s = self.choose(bs, worst[1], worst[2])
        if s is None:
            return None
        i, j, v = s
        out = [{"split": [i, j], "value": v}]
        for lo, hi in ((-np.inf, v), (v + 1, np.inf)):
            t = self.tree(self.cut(bs, i, j, lo, hi), cuts + [(i, j)])
            if t is None:
                return None
            out += t
        return out

    def prove(self):
        """The proof, or ``None``."""
        self.first_attack()
        bs = self.G.forward()
        steps = []
        if any(self.close(bs, q, [])[0] is None for q in range(len(self.clauses))):
            bs = self.G.ranges(bs)
            steps = [{"ranges": True}]
        t = self.tree(bs, [])
        return None if t is None else steps + t


def search(ops, lo, hi, clauses, max_leaves, test):
    """The proof of a ``quantized-graph-proof`` certificate, or ``None``; ``test`` raises on a
    counterexample, given an integer input."""
    return Search(Graph(ops, lo, hi), clauses, max_leaves, test).prove()
