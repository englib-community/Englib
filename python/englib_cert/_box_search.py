"""Proofs by halving the box of the inputs, many boxes at a time, for networks with few inputs
(needs numpy): the search behind ``onnx-vnnlib-proof``, on the bounds of ``_graph_backward``.

A box is a leaf when backward bounds from its own ranges prove one of the claims or a weighted sum
of them, with the checker's own slopes or with better ones; else the signs of a few neurons are
split, if that is not too long; else the box is halved, in the input whose halves lack the least.
Finding the ranges of a box is what costs most, in the checker too, so a good choice of the input is
worth several bounds here. Solutions of the query are looked for first, and near the boxes that
resist. Nothing here is trusted.
"""

from __future__ import annotations

import copy

import numpy as np

from ._graph_backward import DENSE, SMALL, TIE, Graph, _times

#: The names this module exports: none, it serves onnx_vnnlib_proof_certificate.
__all__ = []

#: Boxes bounded together.
BOXES = 64
#: Better slopes are looked for when the bound of a box lacks less than this part of what the whole
#: box lacks, in this many steps.
CLOSE, CLIMB = 0.5, 20
#: Splits on neurons may then replace a halving, with at most so many leaves, when the bound lacks
#: less than this part of what the whole box lacks: choices that worked on the networks tried.
NEAR, NEURON_LEAVES = 0.15, 40
#: They may take as much work as the bounds of the boxes, a step of ascent counting as STEP rows
#: carried back, and that of START rows more: about the times on small networks.
STEP, START = 20, 50000
#: This share is smaller when fewer than 1 in WORTH of the boxes tried are proved so, down to LEAST.
WORTH, LEAST = 4.0, 0.25
#: A halving is chosen by trying every input, when the best one brings the bounds of the two halves
#: nearer to 0 by this part of the bound of the box; else by the coefficients of the inputs. (The
#: boxes proved count for all that they lacked, so a halving that proves one half is a good one.)
HELPS = 0.3
#: One box in FAIR along a path is halved in the input with the largest part in the bound, its
#: coefficient times its width, where a coefficient counts for at least FLOOR times the largest one.
FAIR, FLOOR = 2, 0.03
#: The weights of several claims: steps towards one of them, of these sizes, exact in binary.
ROUNDS, MIXES = 3, (0.125, 0.25, 0.5, 0.75)
#: In search of a solution: the inputs tried first in the whole box, those kept, those tried near
#: each of them, those kept in a look at some boxes, and the numbers of a node computed together.
SAMPLES, ELITE, NEARBY, LOOKS, CHUNK = 50000, 64, 32, 8, 2e6
#: A bound must exceed 0 by this, relative to the size of the claims in the box, to be kept: more
#: than the rounding of the search, in single precision for the ranges.
EDGE = 2e-6
#: The choices tried for ties, by the number of the ReLU: all low, all high, then two mixed ones,
#: that repeat after so many ReLUs.
TIES = np.ones((4, 97))
TIES[0] = -1
TIES[2:] = np.random.default_rng(0).choice([-1, 1], TIES[2:].shape)
#: Operations spent first in each of the two parts of this search, about a second.
ATTACK = 2e9
#: Numbers in the ranges kept for the halves of the boxes, of 8 bytes: some hundred MB.
KEPT = 2.5e7
#: Rows bounded together, to keep the memory small.
ROWS = 16384


def _sparse(A):
    return hasattr(A, "tocsr")


def _entries(W):
    return W.nnz if _sparse(W) else W.size


def _dense(A):
    """An array in place of a sparse matrix with many entries."""
    return A.toarray() if _sparse(A) and A.nnz > DENSE * A.shape[0] * A.shape[1] else A


def _thin(W):
    """A matrix kept as ``_graph_backward._matrix`` keeps it."""
    if _sparse(W):
        W.eliminate_zeros()
        return W.toarray() if W.shape[0] * W.shape[1] <= SMALL else _dense(W)
    return W


def _plus(A, B):
    """The sum, where ``A`` may be missing."""
    if A is None:
        return B
    if _sparse(A) != _sparse(B):
        A, B = (v.toarray() if _sparse(v) else v for v in (A, B))
    return A + B


class Boxes(Graph):
    """A graph on many boxes of its input: the entry of each array of bounds starts with the box."""

    def __init__(self, *args):
        super().__init__(*args)
        self.join()

    #: The slope of the line below a ReLU changes where its input goes as far below 0 as above. Near
    #: that, the rounding decides: ``tie`` moves the change a little, by one of the ``TIES``.
    tie: int | None = None

    def tied(self, low, up):
        """The boxes with a ReLU near that change."""
        out = np.zeros(len(low[0]), bool)
        for i in self.bent or [i for i, op in enumerate(self.ops) if op[0] == "leaky"]:
            l, u = low[self.ops[i][1]], up[self.ops[i][1]]
            out |= ((l < 0) & (u > 0) & (np.abs(l + u) < TIE * (u - l))).any(1)
        return out

    def with_tie(self, tie):
        """The same graph with this choice near a tie, in double precision."""
        S = copy.copy(self)
        S.short, S.single, S.tie = self.maps, False, tie
        return S

    def sure_ranges(self, lo, hi):
        """The ranges in double precision, the widest ones for the choices ``TIES``; and the entries
        of the nodes that differ, or are ties."""
        found = [self.with_tie(t).ranges_of(lo, hi) for t in range(len(TIES))]
        out: tuple = ([], [], [])
        for ls, us in zip(*(zip(*side) for side in zip(*found))):
            l, u = np.min(ls, 0), np.max(us, 0)
            wide = TIE * (u - l)
            out[0].append(l)
            out[1].append(u)
            out[2].append((np.max(ls, 0) - l > wide) | (u - np.min(us, 0) > wide)
                          | (np.abs(l + u) <= wide))
        return out

    #: Whether the lines are kept in single precision.
    single = True

    def join(self):
        """Prepares ``down``: consecutive affine maps as one where that has fewer entries, by the
        number of the last one, as the node it starts from, its matrix and its constants."""
        reads = [0] * (len(self.ops) + 1)
        for op in self.ops:
            for s in op[1:3] if op[0] == "add" else op[1:2]:
                reads[s] += 1
        self.maps: dict = {}
        #: The absolute values of the matrices.
        self.sizes: dict = {}
        for i, op in enumerate(self.ops):
            if op[0] != "affine":
                continue
            self.sizes[id(op[2])] = abs(op[2])
            s, W, b = op[1:4]
            if s > 0 and s - 1 in self.maps and reads[s] == 1:
                r, V, c = self.maps[s - 1]
                both = _thin(W @ V)
                if _entries(both) <= _entries(W) + _entries(V):
                    s, W, b = r, both, np.asarray(W @ c) + b
            self.maps[i] = s, W, b
        #: The same in single precision, for the many rows of the ranges.
        self.short = {i: (s, W.astype(np.float32), b.astype(np.float32))
                      for i, (s, W, b) in self.maps.items()}

    def ranges_of(self, lo, hi, forms=None):
        """``ranges`` for the boxes ``lo[n], hi[n]``. ``forms`` receives the linear bounds found:
        the node, the boxes and the entries, one for each row, the sign (1: lower bounds, -1: lower
        bounds of the opposites), the bounds and the coefficients of the inputs."""
        low, up = [lo], [hi]
        for op in self.ops:
            l, u = self._box(op, low, up)
            low.append(l)
            up.append(u)
        lines: list = [None] * len(self.ops)
        for i, op in enumerate(self.ops):
            l, u = self._box(op, low, up)
            low[i + 1], up[i + 1] = np.maximum(low[i + 1], l), np.minimum(up[i + 1], u)
            if op[0] == "leaky":
                lines[i] = self._lines(op[2], low[op[1]], up[op[1]])
            elif op[0] == "less":
                lines[i] = self._less_lines(op, low, up)
            if lines[i] is not None and self.single:
                lines[i] = tuple(np.asarray(v, np.float32) for v in lines[i])
            if op[0] not in ("affine", "add") or (op[0] == "affine" and op[1] == 0):
                continue
            if len(op) > 3 and op[0] == "add":  # a node with a twin: from the twin's box
                un = (low[i + 1] < 0) & (up[i + 1] > 0)
                l, u = self._box(op[:3], low, up)
                low[i + 1] = np.where(un, np.maximum(low[i + 1], l), low[i + 1])
                up[i + 1] = np.where(un, np.minimum(up[i + 1], u), up[i + 1])
                continue
            readers = {o[0] for o in self.ops if o[1] == i + 1 and o[0] not in ("affine", "add")}
            if not readers:
                continue
            some = np.ones(low[i + 1].shape, bool)
            if readers == {"leaky"}:
                some = (low[i + 1] < 0) & (up[i + 1] > 0)
            elif readers == {"less"}:
                some = self._matters(i + 1, low, up)
            box, js = np.nonzero(some)
            for k in range(0, len(js), ROWS):
                b, j = box[k:k + ROWS], js[k:k + ROWS]
                for sign, side, best in ((1.0, low, np.maximum), (-1.0, up, np.minimum)):
                    v, A, _ = self.down(i + 1, (sign, j), 0.0, 0.0, low, up, lines, b)
                    if forms is not None:
                        A = np.broadcast_to(A, (len(j), len(lo[0])))
                        forms.append((i + 1, b, j, sign, v, A))
                    side[i + 1][b, j] = best(side[i + 1][b, j], sign * v)
        return low, up

    def ranges_from(self, lo, hi, low, up, forms, box, back, n):
        """Quick ranges for the boxes ``lo[c], hi[c]``, parts of the boxes ``box[c]`` whose ranges
        are ``low, up`` with the linear bounds ``forms``: true, but not as good as ``ranges_of``.
        Box ``b`` has the parts ``back[b]``, ``back[b] + n``, ``back[b] + 2 n``, …, or none if
        ``back[b] < 0``."""
        by_node: dict = {}
        for f in forms:
            by_node.setdefault(f[0], []).append(f)
        l, u, many = [lo], [hi], np.arange(len(box) // n)
        for i, op in enumerate(self.ops):
            a, b = self._box(op, l, u)
            if op[0] == "add" and len(op) > 3:
                c, d = self._box(op[:3], l, u)
                a, b = np.maximum(a, c), np.minimum(b, d)
            a, b = np.maximum(a, low[i + 1][box]), np.minimum(b, up[i + 1][box])
            for _, of, j, sign, v, A in by_node.get(i + 1, ()):
                on = np.nonzero(back[of] >= 0)[0]
                if not len(on):
                    continue
                of, j, v, A = of[on], j[on], v[on], A[on]
                part = (back[of][:, None] + n * many).ravel()
                free = np.nonzero(hi[0] > lo[0])[0]
                entry = np.repeat(j, len(many))
                # what the bound gains in each part, from its narrower inputs
                near = np.where(A >= 0, low[0][of], up[0][of])
                gain = np.zeros(len(part))
                for k in free:
                    c = np.repeat(A[:, k], len(many))
                    gain += c * (np.where(c >= 0, lo[part, k], hi[part, k])
                                 - np.repeat(near[:, k], len(many)))
                v = np.repeat(v, len(many)) + gain
                if sign > 0:
                    a[part, entry] = np.maximum(a[part, entry], v)
                else:
                    b[part, entry] = np.minimum(b[part, entry], -v)
            l.append(a)
            u.append(b)
        return l, u

    def _lines(self, a, l, u):
        """What replaces a leaky ReLU of slope ``a <= 1``, with the checker's own slopes: that for a
        coefficient at least 0, then that for one below 0, then the constant for each of the two in
        the other order."""
        un = (l < 0) & (u > 0)
        chord = (u - a * l) / np.where(un, u - l, 1.0)
        move = 0.0
        if self.tie is not None:
            move = TIE * TIES[self.tie][np.arange(l.shape[-1]) % TIES.shape[1]]
        one = np.where(-l < u + move * (u - l), 1.0, a)
        top = np.where(un, chord, np.where(l >= 0, 1.0, a))
        return np.where(un, one, top), top, np.where(un, (a - top) * l, 0.0), 0.0

    def down(self, top, C, E, c, low, up, lines, b):
        """``back`` with the checker's own slopes for rows in the boxes ``b``: quicker, for affine
        maps, sums and leaky ReLUs of slope at most 1. The bounds, the coefficients of the inputs
        and the inputs that give the bounds. ``C``: rows, or a sign and an entry for each row."""
        if any(op[0] not in ("affine", "add", "less") and (op[0] != "leaky" or op[2] > 1)
               for op in self.ops[:top]):
            if isinstance(C, tuple):
                C = self._units(top, *C).astype(float)
            val, x = self.back(top, C, E, c, [v[b] for v in low[:top + 1]],
                               [v[b] for v in up[:top + 1]], self.auto)
            return val, self.last, x
        maps = self.maps
        if isinstance(C, tuple):
            maps = self.short
            if top - 1 in maps:                     # the rows of the matrix
                s, W, k = maps[top - 1]
                form, c, top = {s: C[0] * W[C[1]]}, c + C[0] * k[C[1]], s
            else:
                form = {top: self._units(top, *C)}
        else:
            form = {top: C}
        for i in range(top - 1, -1, -1):
            A = form.pop(i + 1, None)
            if A is None:
                continue
            op = self.ops[i]
            if op[0] == "affine":
                s, W, k = maps[i]
                c, B = c + A @ k, _dense(A @ W) if _sparse(A) else _times(A, W)
                form[s] = _plus(form.get(s), B)
                continue
            if op[0] == "add":
                form[op[2]] = _plus(form.get(op[2]), A)
                B = A
            else:
                line = lines[i] or (self._less_lines(op, low, up) if op[0] == "less" else
                                    self._lines(op[2], low[op[1]], up[op[1]]))
                if _sparse(A):
                    B, k = self._through(A, line, b)
                    c, form[op[1]] = c + k, _plus(form.get(op[1]), B)
                    continue
                N = np.minimum(A, 0.0)
                c = c + np.einsum("ij,ij->i", N, line[2][b])
                if op[0] == "less":
                    c = c + np.einsum("ij,ij->i", A - N, line[3][b])
                B = (A - N) * line[0][b] + N * line[1][b]
            form[op[1]] = _plus(form.get(op[1]), B)
        A = form.get(0, 0)
        A = np.asarray(A.toarray() if _sparse(A) else A, float) + E
        x = np.where(A >= 0, low[0][b], up[0][b])
        return c + (A * x).sum(-1), A, x

    def _units(self, top, sign, j):
        """The rows with ``sign`` at the entries ``j`` of a node, and 0 elsewhere."""
        unit = np.zeros((len(j), self.size[top]), np.float32)
        unit[np.arange(len(j)), j] = sign
        return unit

    @staticmethod
    def _through(A, line, b):
        """A sparse ``A`` carried back through a node with these lines, and the constants."""
        A = A.tocsr()
        row, col, v = np.repeat(np.arange(A.shape[0]), np.diff(A.indptr)), A.indices, A.data
        box, neg = b[row], v < 0
        k = v * np.where(neg, line[2][box, col], line[3][box, col] if np.ndim(line[3]) else 0.0)
        B = A.copy()
        B.data = v * np.where(neg, line[1][box, col], line[0][box, col])
        return B, np.bincount(row, k, A.shape[0])

    def _box(self, op, low, up):
        kind, l, u = op[0], low[op[1]], up[op[1]]
        if kind == "affine":
            c, r = (l + u) / 2, (u - l) / 2
            size = self.sizes.get(id(op[2]))
            mid = np.asarray((op[2] @ c.T).T) + op[3]
            wide = np.asarray(((abs(op[2]) if size is None else size) @ r.T).T)
            return mid - wide, mid + wide
        if kind == "max":
            return l[:, op[2]].max(-1), u[:, op[2]].max(-1)
        if kind == "softmax":
            el, eu = np.exp(np.clip(l, -700, 700)), np.exp(np.clip(u, -700, 700))
            return (1 / (1 + (eu.sum(-1, keepdims=True) - eu) / el),
                    1 / (1 + (el.sum(-1, keepdims=True) - el) / eu))
        return self.box(op, low, up)


class Twins(Boxes):
    """Two networks that are nearly the same, side by side (``GraphFast.Twins`` of the checker):
    each node of the second is its twin plus a difference, which has nodes of its own. ``pairs``:
    from a node to its twin. Affine maps, sums and ReLUs only."""

    def __init__(self, S, pairs):
        self.__dict__.update(S.__dict__)
        #: The graph without the differences.
        self.plain = S
        self.bent, self.steps = [], 0
        self.ops, self.size, at, dif = [], [S.size[0]], {0: 0}, {}

        def put(op, n):
            self.ops.append(op)
            self.size.append(n)
            return len(self.ops)

        def nothing(n):
            return put(("affine", 0, np.zeros((n, S.size[0])), np.zeros(n)), n)

        #: For a difference that a ReLU reads: the operations of its node and of the twin.
        self.pair: dict = {}
        for i, op in enumerate(S.ops):
            n, s = S.size[i + 1], pairs.get(i + 1)
            own = (op[0], at[op[1]], *((at[op[2]],) if op[0] == "add" else op[2:]))
            if s is None:
                at[i + 1] = put(own, n)
                continue
            twin = S.ops[s - 1]
            if op[0] == "affine":
                less = op[2] - twin[2], op[3] - twin[3]
                d = put(("affine", at[twin[1]], *less), n)
                if op[1] != twin[1]:
                    d = put(("add", d, put(("affine", dif[op[1]], op[2], np.zeros(n)), n)), n)
            elif op[0] == "add":
                parts = [dif[a] if a != b else nothing(n) for a, b in zip(op[1:3], twin[1:3])]
                d = put(("add", *parts), n)
            else:
                d = put(("less", dif[op[1]], at[op[1]], at[twin[1]]), n)
            dif[i + 1] = d
            at[i + 1] = put(("add", at[s], d, own), n)
            self.pair[d] = at[i + 1], at[s]
        self.top = len(self.ops)
        self.join()

    @staticmethod
    def fits(S, pairs) -> bool:
        """Whether the pairs are operations of the same kind and shapes, on nodes that are twins or
        the same, all of the kinds that have a difference."""
        def same(a, b):
            return a == b or pairs.get(a) == b
        for t, s in pairs.items():
            p, q = S.ops[t - 1], S.ops[s - 1]
            if p[0] != q[0] or S.size[t] != S.size[s] or not same(p[1], q[1]) or not (
                    p[0] == "affine" or (p[0] == "add" and same(p[2], q[2]))
                    or (p[0] == "leaky" and p[2] == q[2] == 0 and p[1] != q[1])):
                return False
        return bool(pairs)

    def on(self, lo, hi):
        S = super().on(lo, hi)
        S.plain, S.bent = self.plain.on(lo, hi), []
        return S

    def _box(self, op, low, up):
        if op[0] == "less":
            d, f = low[op[1]], up[op[1]]
            return np.minimum(d, 0), np.maximum(f, 0)
        # a node with a twin: by its own operation
        return super()._box(op[3] if op[0] == "add" and len(op) > 3 else op, low, up)

    def _matters(self, d, low, up):
        t, s = self.pair[d]
        own = self._box(self.ops[t - 1][3], low, up)
        l, u = np.maximum(low[t], own[0]), np.minimum(up[t], own[1])
        return ~((l >= 0) & (low[s] >= 0)) & ~((u <= 0) & (up[s] <= 0))

    @staticmethod
    def _less_lines(op, low, up):
        """The planes of ``lessPlane`` of the checker, in the form of ``_lines``."""
        l, u = low[op[1]], up[op[1]]
        on = (low[op[2]] >= 0) & (low[op[3]] >= 0)
        off = (up[op[2]] <= 0) & (up[op[3]] <= 0)
        mix = (l < 0) & (u > 0)
        w = np.where(mix, u - l, 1.0)
        a = np.where(on, 1.0, np.where(off, 0.0, np.where(mix, -l / w, np.where(u <= 0, 1.0, 0.0))))
        b = np.where(on, 1.0, np.where(off, 0.0, np.where(mix, u / w, np.where(l >= 0, 1.0, 0.0))))
        mix = mix & ~on & ~off
        return a, b, np.where(mix, -b * l, 0.0), np.where(mix, -a * u, 0.0)


class _Halving:
    """The search of ``prove`` and ``prove_all``: ``groups`` holds, for each disjunct, the claims of
    which every input must meet one, and ``tests`` the function that receives inputs that may break
    all of them. A box is bounded once for all the disjuncts, and halved for those that are not
    proved there: the proof of a disjunct ends at the first boxes that prove it."""

    def __init__(self, S, groups, max_leaves, tests, hints=None):
        self.S, self.max_leaves, self.tests = S, max_leaves, tests
        self.plain = getattr(S, "plain", S)
        claims = [claim for g in groups for claim in g]
        self.C = np.array([[-float(v) for v in c] for _, c, _, _ in claims])
        self.E = np.array([[-float(v) for v in a] for a, _, _, _ in claims])
        self.c0 = np.array([float(d) for _, _, d, _ in claims])
        ends = np.cumsum([0] + [len(g) for g in groups])
        self.parts = [slice(a, b) for a, b in zip(ends, ends[1:])]
        #: The inputs that are not fixed.
        self.free = np.nonzero(S.hi > S.lo)[0]
        self.root = None
        #: The steps found: by box (its path) and disjunct for the leaves, by box for the halvings.
        self.found: dict = {}
        self.cuts: dict = {}
        #: The trees of splits to follow, by box.
        self.trees = {(): hints or {}}
        self.leaves = np.zeros(len(groups), int)
        #: The last batches of ``bounds`` found by ``choose``, each with its number of boxes; one
        #: that is too old is emptied.
        self.kept: list = []
        self.rng = np.random.default_rng(0)
        #: The products and other operations in one run of the network, about; the runs together.
        self.effort = sum(_entries(op[2]) for op in self.plain.ops if op[0] == "affine") + 4 * sum(
            self.plain.size)
        self.chunk = int(max(64, CHUNK / max(self.plain.size)))
        #: The work done on boxes and on neurons, in rows carried back through one operation.
        self.on_boxes = self.on_neurons = 0.0
        #: The boxes where neurons were tried, and those proved so.
        self.tried = self.won = 0

    def claims(self, L, U, low, up, weights=None, S=None):
        """For each box and each claim (or each weighting of the claims, one for each box), the
        constant and the coefficients of the inputs in a linear lower bound."""
        S, n, k = S or self.S, len(L), len(self.c0)
        if weights is None:
            C, E, c = np.tile(self.C, (n, 1)), np.tile(self.E, (n, 1)), np.tile(self.c0, n)
        else:
            k, C, E, c = 1, weights @ self.C, weights @ self.E, weights @ self.c0
        self.on_boxes += len(C) * S.top
        val, A, x = S.down(S.top, C, E, c, low, up, [None] * len(S.ops), np.repeat(np.arange(n), k))
        c = val - (A * x).sum(-1)
        return c.reshape(n, k), A.reshape(n, k, -1)

    def best(self, c, A, L, U, rounds):
        """For each box and each disjunct, the best bound found of a weighted sum of its claims, and
        the weights: the best claim, then ``rounds`` steps towards another one."""
        n, vals, weights = len(L), [], np.zeros(c.shape)
        at = np.arange(n)

        def bound(c, A):
            return c + np.minimum(A * L[:, None], A * U[:, None]).sum(-1)

        for p in self.parts:
            k, b, B = p.stop - p.start, c[:, p], A[:, p]
            v = bound(b, B)
            j = v.argmax(1)
            val, w = v[at, j], np.eye(k)[j]
            for _ in range(rounds if k > 1 else 0):
                tries = np.concatenate([(1 - t) * w[:, None] + t * np.eye(k) for t in MIXES], 1)
                v = bound(np.einsum("nmk,nk->nm", tries, b), tries @ B)
                j = v.argmax(1)
                more = v[at, j] > val
                val, w = np.where(more, v[at, j], val), np.where(more[:, None], tries[at, j], w)
            vals.append(val)
            weights[:, p] = w
        return np.stack(vals, 1), weights

    @staticmethod
    def lacks(val, todo, goal):
        """What the bounds of the disjuncts that a box still has to prove lack, in all."""
        return np.where(todo, np.minimum(val - goal[:, None], 0), 0).sum(1)

    def margin(self, low, up):
        """What a bound must exceed in each box, for the rounding of the search."""
        top = np.maximum(np.abs(low[-1]), np.abs(up[-1]))
        return EDGE * (1 + np.abs(self.c0) + top @ np.abs(self.C).T).max(1)

    def broken(self, x):
        """What the claims of each disjunct lack to be all broken at the inputs ``x``: nothing when
        it is below 0."""
        out = []
        for k in range(0, len(x), self.chunk):
            y = x[k:k + self.chunk]
            v = self.c0 + self.plain.run(y)[-1] @ self.C.T + y @ self.E.T
            out.append(np.stack([v[:, p].max(1) for p in self.parts], 1))
        return np.concatenate(out)

    def refine(self, d, x, val, scale, rounds):
        """Looks for a solution of a disjunct around the inputs ``x``, where its claims have the
        values ``val``: random inputs near them, then near the best of all, and so on, ever nearer.
        (Steps along the gradient jump over the small regions where the solutions of such queries
        are.)"""
        lo, hi, rng = self.S.lo, self.S.hi, self.rng
        for _ in range(rounds):
            z = np.repeat(x, NEARBY, 0)
            z = z + scale * rng.standard_normal(z.shape) * (rng.random(z.shape) < 0.5)
            z = np.clip(z, lo, hi)
            all_, vals = np.concatenate([x, z]), np.concatenate([val, self.broken(z)[:, d]])
            best = np.argsort(vals, kind="stable")[:len(x)]
            x, val, scale = all_[best], vals[best], 0.7 * scale
            if (val < 0).sum() >= min(len(x), 4):
                break
        for y in x[val < 0][:4]:
            self.tests[d](y)

    def sample(self):
        """Looks for solutions in the whole box."""
        S = self.S
        n = int(min(SAMPLES, ATTACK / self.effort))
        x = S.lo + (S.hi - S.lo) * self.rng.random((max(n, ELITE), len(S.lo)))
        for d, val in enumerate(self.broken(x).T):
            best = np.argsort(val, kind="stable")[:ELITE]
            rounds = int(min(16, ATTACK / self.effort / (ELITE * NEARBY)))
            self.refine(d, x[best], val[best], 0.1 * (S.hi - S.lo), rounds)

    def look(self, L, U, A, val, todo):
        """Looks for a solution around the middles and the worst corners of the boxes, for the
        disjunct whose claims are nearest to be broken at one of them."""
        at = np.arange(len(L))
        g = np.where(todo, val, np.inf).argmin(1)
        x = np.concatenate([(L + U) / 2, np.where(A[at, g] >= 0, L, U)])
        v = np.where(np.tile(todo, (2, 1)), self.broken(x), np.inf)
        d = int(v.min(0).argmin())
        best = np.argsort(v[:, d], kind="stable")[:LOOKS]
        best = best[np.isfinite(v[best, d])]
        self.refine(d, x[best], v[best, d], (U - L)[best % len(L)].max(0), 4)

    def bounds(self, L, U):
        """The ranges of boxes, their linear bounds and those of the claims."""
        forms: list = []
        low, up = self.S.ranges_of(L, U, forms)
        self.on_boxes += sum(len(f[1]) * f[0] for f in forms)
        return low, up, forms, *self.claims(L, U, low, up)

    def gather(self, L, U, known):
        """``bounds``, with those already computed: ``known[n]`` is None, or a batch that ``choose``
        kept and the number of the box in it. First the order of the boxes in the result."""
        by_batch: dict = {}
        for n, k in enumerate(known):
            batch = k[0] if k is not None and k[0] else None
            by_batch.setdefault(id(batch), (batch, [], []))[1].append(n)
            by_batch[id(batch)][2].append(k[1] if batch else 0)
        order, parts, start = [], [], 0
        for batch, ns, at in by_batch.values():
            order += ns
            low, up, forms, c, A = batch[0] if batch else self.bounds(L[ns], U[ns])
            if batch:
                low, up = ([v[at] for v in side] for side in (low, up))
                c, A = c[at], A[at]
                place = np.full(batch[1], -1)
                place[at] = np.arange(len(at))
            else:
                place = np.arange(len(ns))
            moved = []
            for i, b, j, sign, v, a in forms:
                on = place[b] >= 0
                moved.append((i, place[b[on]] + start, j[on], sign, v[on], a[on]))
            parts.append((low, up, moved, c, A))
            start += len(ns)
        low, up = ([np.concatenate(v) for v in zip(*(p[k] for p in parts))] for k in (0, 1))
        return (order, low, up, [f for p in parts for f in p[2]],
                *(np.concatenate([p[k] for p in parts]) for k in (3, 4)))

    def treat(self, paths, L, U, todo, known):
        """Bounds the boxes ``L[n], U[n]``, whose disjuncts ``todo[n]`` are to be proved. What is
        proved goes to ``found``; returns the other boxes, each with its halving and what is known
        of the two halves (``gather``)."""
        S = self.S
        order, low, up, forms, c, A = self.gather(L, U, known)
        paths, L, U, todo = [paths[n] for n in order], L[order], U[order], todo[order]
        goal = self.margin(low, up)
        val, w = self.best(c, A, L, U, ROUNDS)
        # a sum of several claims is bounded again: its slopes are not those of each claim
        ok = todo & (val > goal[:, None])
        for d, p in enumerate(self.parts):
            some = np.nonzero(ok[:, d] & ((w[:, p] > 0).sum(1) > 1))[0]
            if len(some):
                one = np.zeros((len(some), len(self.c0)))
                one[:, p] = w[some, p]
                b, B = self.claims(L[some], U[some], [v[some] for v in low], [v[some] for v in up],
                                   one)
                val[some, d] = b[:, 0] + np.minimum(B[:, 0] * L[some], B[:, 0] * U[some]).sum(-1)
                ok[some, d] = val[some, d] > goal[some]
        if self.root is None:
            self.root = float(val[0].min())
        entries, doubt = self.settle(L, U, low, up, goal, val, w, todo, ok)
        for n, d in zip(*np.nonzero(ok)):
            p = self.parts[d]
            weights = {} if p.stop - p.start == 1 else {"weights": w[n, p].tolist()}
            self.leaf(paths[n], d, [{"ranges": True},
                                    {"backward": [entries.get((n, d), weights)]}])
        todo = todo & ~ok
        hard = np.nonzero(todo.any(1))[0]
        if not len(hard):
            return []
        forms_of = np.stack([np.einsum("nk,nkd->nd", w[:, p], A[:, p]) for p in self.parts], 1)
        self.look(L[hard], U[hard], forms_of[hard], val[hard], todo[hard])
        if len(self.parts) == 1 and S.bent:
            done = self.neurons(hard, val[:, 0], low, up, goal, doubt)
            for n, steps in done.items():
                self.leaf(paths[n], 0, steps)
            hard = np.array([n for n in hard if n not in done], int)
        if not len(hard):
            return []
        more, rest = [], []
        for n in hard:
            tree = self.trees.pop(paths[n], {})
            if "split" not in tree:
                rest.append(n)
                continue
            j, v = tree["split"][1], float(tree["value"])
            more.append((paths[n], L[n], U[n], todo[n], j, v, (None, None)))
            for side, name in enumerate(("below", "above")):
                self.trees[paths[n] + (side,)] = tree[name]
        if rest:
            cuts = self.choose(paths, np.array(rest), L, U, low, up, forms, val, todo, A, goal)
            more += [(paths[n], L[n], U[n], todo[n], *cut) for n, cut in zip(rest, cuts)]
        return more

    def settle(self, L, U, low, up, goal, val, weights, todo, ok):
        """Where the rounding decides a slope (``tie``), finds the ranges again in double
        precision, for several choices, and keeps a proof in ``ok`` only if it holds for all.
        Returns the entries of the proofs that then name the slopes in doubt, by box and disjunct,
        and these slopes, by box."""
        S, entries, doubt = self.S, {}, {}
        near = ok | (todo & (val > CLOSE * min(self.root, 0.0)))
        at = np.nonzero(near.any(1) & S.tied(low, up))[0]
        if not len(at):
            return entries, doubt
        l, u, loose = S.sure_ranges(L[at], U[at])
        for k in range(len(low)):
            low[k][at], up[k][at] = l[k], u[k]
        for q, n in enumerate(at if S.bent else ()):
            doubt[n] = {i: loose[S.ops[i][1]][q] for i in S.bent}
            box = [v[q] for v in l], [v[q] for v in u]
            for d in np.nonzero(ok[n])[0]:
                p = self.parts[d]
                one = p.stop - p.start == 1
                claims = [v[p.start] if one else v[p] for v in (self.C, self.E, self.c0)]
                entries[n, d], v = S.write(claims, *box, None, None if one else weights[n, p], 17,
                                           doubt[n])
                ok[n, d] = v > goal[n]
        for d, p in enumerate(() if S.bent else self.parts):
            one = np.zeros((len(at), len(self.c0)))
            one[:, p] = weights[at, p]
            for tie in range(len(TIES)):
                c, A = self.claims(L[at], U[at], l, u, one, S.with_tie(tie))
                v = c[:, 0] + np.minimum(A[:, 0] * L[at], A[:, 0] * U[at]).sum(-1)
                ok[at, d] &= v > goal[at]
        return entries, doubt

    def leaf(self, path, d, steps):
        self.found[path, d] = steps
        self.leaves[d] += sum("backward" in s for s in steps)

    def choose(self, paths, hard, L, U, low, up, forms, val, todo, A, goal):
        """The input to halve in each of the boxes ``hard``, with the value of the cut and what is
        known of the halves: the one whose halves lack the least, by quick bounds that keep the
        linear bounds of the ranges found for the whole box, then by the bounds of the two best; or,
        where no halving helps much, the input with the largest part in the bound."""
        S, n, k = self.S, len(hard), len(self.free)
        lacks = self.lacks(val, todo, goal)[hard]
        size = sum(np.abs(A[hard, p]).max(1) * todo[hard, d, None]
                   for d, p in enumerate(self.parts))[:, self.free]
        size = np.maximum(size, FLOOR * size.max(1, keepdims=True) + 1e-9)
        weight = size * (U - L)[hard][:, self.free]
        middle = (L + U)[hard][:, self.free] / 2
        cut = np.array([[float(f"{v:.12g}") for v in row] for row in middle])
        known: list = [(None, None)] * n
        if k == 1:
            return [(int(self.free[0]), v, (None, None)) for v in cut[:, 0].tolist()]
        # child (side, input, box), in this order
        lo, hi = np.tile(L[hard], (2, k, 1, 1)), np.tile(U[hard], (2, k, 1, 1))
        for i, j in enumerate(self.free):
            lo[1, i, :, j] = hi[0, i, :, j] = cut[:, i]
        box = np.tile(hard, 2 * k)
        lo, hi = lo.reshape(len(box), -1), hi.reshape(len(box), -1)
        back = np.full(len(L), -1)
        back[hard] = np.arange(n)
        l, u = S.ranges_from(lo, hi, low, up, forms, box, back, n)
        got, _ = self.best(*self.claims(lo, hi, l, u), lo, hi, 1)
        score = self.lacks(got, todo[box], goal[box]).reshape(2, k, n).sum(0)
        # the largest one always competes; and at every other depth it is taken, so that no input is
        # halved again and again for a gain in one half only
        at, large = np.arange(n), weight.argmax(1)
        order = np.argsort(-score, 0, kind="stable")
        tops = np.stack([order[0], np.where(large == order[0], order[1], large)])
        fair = np.array([len(paths[h]) % FAIR == FAIR - 1 for h in hard])
        best = np.where(fair, large, tops[0])
        near = np.nonzero(~fair)[0]
        if len(near):
            tops, m = tops[:, near], len(near)
            box = (near + n * tops).ravel()
            box = np.concatenate([box, box + n * k])
            batch = [self.bounds(lo[box], hi[box]), len(box)]
            self.kept.append(batch)
            while len(self.kept) > 1 and 2 * sum(S.size) * sum(b[1] for b in self.kept) > KEPT:
                self.kept.pop(0).clear()
            got, _ = self.best(*batch[0][3:], lo[box], hi[box], 1)
            of = hard[box % n]
            again = self.lacks(got, todo[of], goal[of]).reshape(2, -1, m).sum(0)
            j = again.argmax(0)
            best[near] = tops[j, np.arange(m)]
            score[best[near], near] = again[j, np.arange(m)]
            for q, b in enumerate(near):
                row = int(j[q]) * m + q
                known[b] = (batch, row), (batch, row + len(tops) * m)
        for b in np.nonzero(~fair & (score[best, at] - 2 * lacks < -HELPS * lacks))[0]:
            if best[b] != large[b]:
                best[b], known[b] = large[b], (None, None)
        return [(int(self.free[i]), float(cut[b, i]), known[b]) for b, i in enumerate(best)]

    def neurons(self, hard, val, low, up, goal, doubt):
        """The boxes proved by better slopes, those that are near also by splits on the signs of a
        few neurons: their numbers, with the steps of their proofs."""
        S, goals = self.S, (self.C, self.E, self.c0)
        boxes = [n for n in hard if val[n] > CLOSE * min(self.root, 0.0)]
        share = min(1.0, max(LEAST, WORTH * self.won / max(self.tried, 1)))
        limit = share * self.on_boxes + START * S.top
        if not boxes or self.on_neurons > limit:
            return {}
        self.tried += len(boxes)
        most = {n: NEURON_LEAVES if val[n] > NEAR * min(self.root, 0.0) else 1 for n in boxes}
        found: dict = {n: {} for n in boxes}
        count = {n: 1 for n in boxes}               # the leaves found and to be found
        nodes = {S.ops[i][1] for i in S.bent}
        todo = [(n, (), {}) for n in boxes]
        while todo:
            if self.on_neurons > 2 * limit:         # too long: only what is finished
                for n, _, _ in todo:
                    found.pop(n, None)
                break
            part, todo = todo[-BOXES:], todo[:-BOXES]
            part = [t for t in part if t[0] in found]
            if not part:
                continue
            at = np.array([n for n, _, _ in part])
            l, u, marks = [v[at] for v in low], [v[at] for v in up], {}
            for s in nodes:
                marks[s] = np.zeros(l[s].shape)
            for p, (_, _, cuts) in enumerate(part):
                for (s, j), v in cuts.items():
                    marks[s][p, j] = v
            for s, m in marks.items():
                l[s] = np.where(m > 0, np.maximum(l[s], 0), l[s])
                u[s] = np.where(m < 0, np.minimum(u[s], 0), u[s])
            sign = {i: marks[S.ops[i][1]] for i in S.bent}
            best, ds, As, w = S.ascend(goals, l, u, sign, goal[at], True, CLIMB)
            self.on_neurons += STEP * CLIMB * len(part) * S.top
            loss = np.zeros((len(part), 0))
            where = []
            for i in S.bent:
                s, a = S.ops[i][1:3]
                if i in As:
                    un = (l[s] < 0) & (u[s] > 0) & ((As[i] >= 0) != (a <= 1))
                    loss = np.concatenate([loss, np.where(un, np.abs(As[i]) * abs(1 - a) * -l[s]
                                                          * u[s] / np.maximum(u[s] - l[s], 1e-300),
                                                          0.0)], 1)
                    where += [(s, j) for j in range(l[s].shape[1])]
            for p, (n, path, cuts) in enumerate(part):
                if n not in found:
                    continue
                if best[p] > goal[n]:
                    entry, v = S.write(goals, [v[p] for v in l], [v[p] for v in u],
                                       {i: d[p] for i, d in ds.items()}, w[p], 6, doubt.get(n))
                    if v > goal[n] / 2:
                        found[n][path] = {"backward": [entry]}
                        continue
                j = int(loss[p].argmax()) if where else 0
                if count[n] >= most[n] or not where or loss[p, j] <= 0:
                    del found[n]
                    continue
                count[n] += 1
                found[n][path] = {"split": list(where[j])}
                todo += [(n, path + (side,), {**cuts, where[j]: 2.0 * side - 1}) for side in (1, 0)]
        self.won += len(found)
        out = {}
        for n, steps in found.items():
            out[n], stack = [{"ranges": True}], [()]
            while stack:
                path = stack.pop()
                out[n].append(steps[path])
                if "split" in steps[path]:
                    stack += [path + (1,), path + (0,)]
        return out

    def prove(self):
        """The steps of a proof of each disjunct, or None."""
        S, G = self.S, len(self.parts)
        for p, test in zip(self.parts, self.tests):
            for x in self.plain.attack(self.C[p], self.E[p], self.c0[p], True):
                test(x)
        self.sample()
        todo = self.treat([()], S.lo[None], S.hi[None], np.ones((1, G), bool), [None])
        while todo:
            # the deepest boxes first, so that the list stays short
            part, todo = todo[-BOXES // 2:], todo[:-BOXES // 2]
            waiting = np.sum([b[3] for b in todo] + [2 * b[3] for b in part], 0)
            if (self.leaves + waiting > self.max_leaves).any():
                return None
            paths, L, U, G, known = [], [], [], [], []
            for side in (1, 0):
                for path, l, u, more, j, cut, halves in part:
                    if not l[j] < cut < u[j]:
                        return None
                    self.cuts[path] = [{"split": [0, j], "value": cut}]
                    l, u = l.copy(), u.copy()
                    (l if side else u)[j] = cut
                    paths.append(path + (side,))
                    L.append(l)
                    U.append(u)
                    G.append(more)
                    known.append(halves[side])
            todo += self.treat(paths, *(np.array(v) for v in (L, U, G)), known)
        proofs = []
        for d in range(len(self.parts)):
            out, stack = [], [()]
            while stack:
                path = stack.pop()
                if (path, d) in self.found:
                    out += self.found[path, d]
                else:
                    out += self.cuts[path]
                    stack += [path + (1,), path + (0,)]
            proofs.append(out)
        return proofs


def least(S, any_of, parts: int) -> float:
    """The best bound of a claim over the box of ``S``, or over the box around its middle that is
    ``parts`` times narrower: to compare ways to bound."""
    H = _Halving(S, [any_of], 1, [lambda x: None])
    mid, wide = (S.lo + S.hi) / 2, (S.hi - S.lo) / 2 / parts
    L, U = (mid - wide)[None], (mid + wide)[None]
    c, A = H.claims(L, U, *S.ranges_of(L, U))
    return float(H.best(c, A, L, U, 0)[0][0, 0])


def prove(S, any_of, max_leaves: int, test, hints=None):
    """The steps of a proof that each input of the box of ``S``, a ``Boxes`` or ``Twins``, meets a
    claim of ``any_of`` (as in ``_graph_backward.search``), or ``None``. ``test`` receives inputs
    that may break every claim. ``hints``: a tree of splits of the inputs to follow, for which a cut
    outside its interval gives ``None``."""
    proofs = prove_all(S, [any_of], max_leaves, [test], hints)
    return proofs and proofs[0]


def prove_all(S, groups, max_leaves: int, tests, hints=None):
    """``prove`` for each ``any_of`` of a list, with a test for each: one search for all of them."""
    return _Halving(S, groups, max_leaves, tests, hints).prove()
