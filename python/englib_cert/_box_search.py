"""Proofs by halving the box of the inputs, many boxes at a time, for networks with few inputs
(needs numpy): the search behind ``onnx-vnnlib-proof``, on the bounds of ``_graph_backward``.

A box is a leaf when backward bounds from its own ranges prove one of the claims, with the checker's
own slopes, or a mix of them, with better slopes; else the signs of a few neurons are split, if that
is not too long; else the box is halved, in the input whose halves lack the least. Finding the ranges
of a box is what costs most in the checker, so a good choice of the input is worth several bounds
here. Nothing here is trusted.
"""

from __future__ import annotations

import numpy as np

from ._graph_backward import MARGIN, Graph, _times, search

#: The names this module exports: none, it serves onnx_vnnlib_proof_certificate.
__all__ = []

#: Boxes bounded together.
BOXES = 64
#: Better slopes are looked for when the bound of a box lacks less than this part of what the whole
#: box lacks, in this many steps.
CLOSE, CLIMB = 0.5, 20
#: Leaves of the splits on neurons that may replace a halving.
NEURON_LEAVES = 40
#: These splits are tried when the best bound lacks less than this part of what the whole box lacks:
#: a choice that worked on the networks tried.
NEAR = 0.15
#: They may take as much work as the bounds of the boxes, a step of ascent counting as STEP boxes,
#: and that of START boxes more: about the times on small networks.
STEP, START = 1.5, 500
#: A halving is chosen by trying every input, when the best one brings the bounds of the two halves
#: nearer to 0 by this part of the bound of the box; else by the coefficients of the inputs.
HELPS = 0.3
#: Rows bounded together, to keep the memory small.
ROWS = 16384


class Boxes(Graph):
    """A graph on many boxes of its input: the entry of each array of bounds starts with the box."""

    def ranges_of(self, lo, hi):
        """``ranges`` for the boxes ``lo[n], hi[n]``."""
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
                at = np.arange(len(j))
                for sign, side, best in ((1.0, low, np.maximum), (-1.0, up, np.minimum)):
                    unit = np.zeros((len(j), self.size[i + 1]))
                    unit[at, j] = sign
                    v = sign * self.down(i + 1, unit, 0.0, 0.0, low, up, lines, b)[0]
                    side[i + 1][b, j] = best(side[i + 1][b, j], v)
        return low, up

    @staticmethod
    def _lines(a, l, u):
        """What replaces a leaky ReLU of slope ``a <= 1``, with the checker's own slopes: that for a
        coefficient at least 0, then that for one below 0, then the constant for each of the two in
        the other order."""
        un = (l < 0) & (u > 0)
        chord = (u - a * l) / np.where(un, u - l, 1.0)
        one, top = np.where(-l < u, 1.0, a), np.where(un, chord, np.where(l >= 0, 1.0, a))
        return np.where(un, one, top), top, np.where(un, (a - top) * l, 0.0), 0.0

    def down(self, top, C, E, c, low, up, lines, b):
        """``back`` with the checker's own slopes for rows in the boxes ``b``: quicker, for affine
        maps, sums and leaky ReLUs of slope at most 1. The bounds, the coefficients of the inputs
        and the inputs that give the bounds."""
        if any(op[0] not in ("affine", "add", "less") and (op[0] != "leaky" or op[2] > 1)
               for op in self.ops[:top]):
            val, x = self.back(top, C, E, c, [v[b] for v in low[:top + 1]],
                               [v[b] for v in up[:top + 1]], self.auto)
            return val, self.last, x
        form = {top: C}
        for i in range(top - 1, -1, -1):
            A = form.pop(i + 1, None)
            if A is None:
                continue
            op = self.ops[i]
            if op[0] == "affine":
                c, B = c + A @ op[3], _times(A, op[2])
            elif op[0] == "add":
                form[op[2]] = form.get(op[2], 0) + A
                B = A
            else:
                line = lines[i] or (self._less_lines(op, low, up) if op[0] == "less" else
                                    self._lines(op[2], low[op[1]], up[op[1]]))
                N = np.minimum(A, 0.0)
                c = c + np.einsum("ij,ij->i", N, line[2][b])
                if op[0] == "less":
                    c = c + np.einsum("ij,ij->i", A - N, line[3][b])
                B = (A - N) * line[0][b] + N * line[1][b]
            form[op[1]] = form.get(op[1], 0) + B
        A = form.get(0, 0) + E
        x = np.where(A >= 0, low[0][b], up[0][b])
        return c + (A * x).sum(-1), A, x

    def _box(self, op, low, up):
        kind, l, u = op[0], low[op[1]], up[op[1]]
        if kind == "affine":
            c, r = (l + u) / 2, (u - l) / 2
            mid, wide = np.asarray((op[2] @ c.T).T) + op[3], np.asarray((abs(op[2]) @ r.T).T)
            return mid - wide, mid + wide
        if kind == "max":
            return l[:, op[2]].max(-1), u[:, op[2]].max(-1)
        if kind == "softmax":
            el, eu = np.exp(np.clip(l, -700, 700)), np.exp(np.clip(u, -700, 700))
            return (1 / (1 + (eu.sum(-1, keepdims=True) - eu) / el),
                    1 / (1 + (el.sum(-1, keepdims=True) - el) / eu))
        return self.box(op, low, up)


class Twins(Boxes):
    """Two networks that are nearly the same, side by side (``GraphFast.Twins`` of the checker): each
    node of the second is its twin plus a difference, which has nodes of its own. ``pairs``: from a
    node to its twin. Affine maps, sums and ReLUs only."""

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
    """The search of ``prove``."""

    def __init__(self, S, any_of, max_leaves, test):
        self.S, self.any_of, self.max_leaves, self.test = S, any_of, max_leaves, test
        self.plain = getattr(S, "plain", S)
        self.C = np.array([[-float(v) for v in c] for _, c, _, _ in any_of])
        self.E = np.array([[-float(v) for v in a] for a, _, _, _ in any_of])
        self.c0 = np.array([float(d) for _, _, d, _ in any_of])
        #: The inputs that are not fixed.
        self.free = np.nonzero(S.hi > S.lo)[0]
        self.goal = 0.0
        #: The work done on boxes and on neurons, in boxes.
        self.boxes = self.ascents = 0.0

    def bound(self, L, U):
        """For the boxes ``L[n], U[n]``: the best bound of one claim, with the checker's own slopes;
        this claim; and the sizes of the coefficients of the inputs in it."""
        S, n, k = self.S, len(L), len(self.c0)
        self.boxes += n
        low, up = S.ranges_of(L, U)
        if not self.goal:
            top = np.maximum(np.abs(low[-1]), np.abs(up[-1]))[0]
            self.goal = MARGIN * float((1 + np.abs(self.c0) + np.abs(self.C) @ top).max())
        C, E, c = np.tile(self.C, (n, 1)), np.tile(self.E, (n, 1)), np.tile(self.c0, n)
        vals, last, xs = S.down(S.top, C, E, c, low, up, [None] * len(S.ops),
                                np.repeat(np.arange(n), k))
        vals, last = vals.reshape(n, k), np.abs(last).reshape(n, k, -1)
        best = vals.argmax(1)
        self.look(np.concatenate([(L + U) / 2, xs.reshape(n, k, -1)[np.arange(n), best]]))
        return vals.max(1), best, last[np.arange(n), best]

    def look(self, x):
        """Tries the inputs where every claim looks broken."""
        vals = self.c0 + self.plain.run(x)[-1] @ self.C.T + x @ self.E.T
        for j in np.nonzero((vals < 0).all(1))[0][:4]:
            self.test(x[j])

    def halves(self, L, U, J):
        """The lower and the upper halves of the boxes in the inputs ``J``."""
        at = np.arange(len(L))
        cut = np.array([float(f"{v:.12g}") for v in (L[at, J] + U[at, J]) / 2])
        down, up = U.copy(), L.copy()
        down[at, J] = up[at, J] = cut
        return cut, (L, down), (up, U)

    def neurons(self, l, u, val, root):
        """The steps of a proof of a box that splits on the signs of a few neurons, or None."""
        if not self.S.bent or val <= NEAR * min(root, 0.0) or self.ascents > self.boxes + START:
            return None
        T = self.S.on(l, u)
        try:
            steps = search(None, l, u, [], self.any_of, NEURON_LEAVES, self.test,
                           graph=T, attack=False)
        except ValueError as err:
            if hasattr(err, "disjunct"):        # a solution of the query
                raise
            steps = None
        self.ascents += STEP * T.steps
        return steps

    def climb(self, boxes, root):
        """For the boxes that are close: the steps that prove them with better slopes, or None, and
        their best bounds."""
        S, out = self.S, [(None, b[3]) for b in boxes]
        close = [n for n, b in enumerate(boxes) if b[3] > CLOSE * min(root, 0.0)]
        if not close or not S.bent:
            return out
        self.boxes += len(close)
        low, up = S.ranges_of(*(np.array([boxes[n][i] for n in close]) for i in (1, 2)))
        sign = {i: np.zeros((len(close), S.size[S.ops[i][1]])) for i in S.bent}
        goals = self.C, self.E, self.c0
        best, ds, _, w = S.ascend(goals, low, up, sign, self.goal, True, CLIMB)
        for p, n in enumerate(close):
            steps = None
            if best[p] > self.goal:
                one = [[v[p] for v in side] for side in (low, up)]
                entry, val = S.write(goals, *one, {i: d[p] for i, d in ds.items()}, w[p], 6)
                if val > self.goal / 2:
                    steps = [{"ranges": True}, {"backward": [entry]}]
            out[n] = steps, max(float(best[p]), boxes[n][3])
        return out

    def leaf(self, claim):
        """The steps that prove a box by one claim."""
        k = len(self.c0)
        weights = {} if k == 1 else {"weights": [int(j == claim) for j in range(k)]}
        return [{"ranges": True}, {"backward": [weights]}]

    def prove(self):
        """The steps of a proof, or None."""
        S, found, leaves = self.S, {}, 0
        for x in self.plain.attack(self.C, self.E, self.c0, True):
            self.test(x)
        L, U = S.lo[None], S.hi[None]
        todo = [((), L[0], U[0], *(v[0] for v in self.bound(L, U)))]
        root = float(todo[0][3])
        while todo:
            # the deepest boxes first, so that the list stays short
            part, todo, hard = todo[-BOXES:], todo[:-BOXES], []
            for path, _, _, _, claim, _ in (b for b in part if b[3] > self.goal):
                found[path] = self.leaf(claim)
                leaves += 1
            part = [b for b in part if b[3] <= self.goal]
            for box, (steps, val) in zip(part, self.climb(part, root)):
                path, l, u = box[:3]
                steps = steps or self.neurons(l, u, val, root)
                if steps is None:
                    hard.append(box)
                else:
                    found[path] = steps
                    leaves += sum("backward" in s for s in steps)
            if leaves + len(todo) + 2 * len(hard) > self.max_leaves:
                return None
            if hard:
                more = self.split(hard, found)
                if more is None:
                    return None
                todo += more
        out, stack = [], [()]
        while stack:
            path = stack.pop()
            out += found[path]
            if "split" in found[path][0] and len(found[path]) == 1:
                stack += [path + (1,), path + (0,)]
        return out

    def split(self, boxes, found):
        """The halves of each box, with their bounds: all inputs are tried."""
        L, U, val, last = (np.array([b[i] for b in boxes]) for i in (1, 2, 3, 5))
        n = len(L)
        tries = []
        for j in self.free:
            cut, low, up = self.halves(L, U, np.full(n, j))
            got = self.bound(np.concatenate([low[0], up[0]]), np.concatenate([low[1], up[1]]))
            tries.append((cut, low, up, got))
        # what the two halves still lack
        score = np.array([np.minimum(got[0], 0).reshape(2, n).sum(0) for *_, got in tries])
        lacks = np.minimum(val, 0)
        by_size = ((last + 1e-9) * (U - L))[:, self.free].argmax(1)
        pick = np.where(score.max(0) - 2 * lacks < -HELPS * lacks, by_size, score.argmax(0))
        out = []
        for i, (path, l, u, *_) in enumerate(boxes):
            cut, low, up, got = tries[pick[i]]
            j = int(self.free[pick[i]])
            if not l[j] < cut[i] < u[j]:
                return None
            found[path] = [{"split": [0, j], "value": float(cut[i])}]
            for side, (a, b) in ((1, up), (0, low)):
                out.append((path + (side,), a[i], b[i], *(v[side * n + i] for v in got)))
        return out


class _Joint(_Halving):
    """The same for several disjuncts on one box, by halving only: a box is bounded once for all. The
    proof of a disjunct stops at the first boxes that prove it."""

    def __init__(self, S, groups, max_leaves, tests):
        super().__init__(S, [claim for g in groups for claim in g], max_leaves, None)
        ends = np.cumsum([0] + [len(g) for g in groups])
        self.parts = [slice(a, b) for a, b in zip(ends, ends[1:])]
        self.tests = tests

    def bound(self, L, U):
        """As before, with the sum of what the disjuncts lack, unless none lacks anything; in place of
        the claim, the best claim of each disjunct, then its bounds; and the coefficients for the
        disjunct that lacks the most."""
        S, n, k = self.S, len(L), len(self.c0)
        low, up = S.ranges_of(L, U)
        if not self.goal:
            top = np.maximum(np.abs(low[-1]), np.abs(up[-1]))[0]
            self.goal = MARGIN * float((1 + np.abs(self.c0) + np.abs(self.C) @ top).max())
        C, E, c = np.tile(self.C, (n, 1)), np.tile(self.E, (n, 1)), np.tile(self.c0, n)
        vals, last, xs = S.down(S.top, C, E, c, low, up, [None] * len(S.ops),
                                np.repeat(np.arange(n), k))
        vals, last, xs = (v.reshape(n, k, *v.shape[1:]) for v in (vals, np.abs(last), xs))
        claims = np.stack([p.start + vals[:, p].argmax(1) for p in self.parts], 1)
        best = np.take_along_axis(vals, claims, 1)
        at = np.arange(n)
        worst = claims[at, best.argmin(1)]
        self.look(np.concatenate([(L + U) / 2, xs[at, worst]]))
        val = np.where(best.min(1) > self.goal, best.min(1), np.minimum(best, 0).sum(1))
        return val, np.stack([claims, best], 1), last[at, worst]

    def look(self, x):
        vals = self.c0 + self.plain.run(x)[-1] @ self.C.T + x @ self.E.T
        for p, test in zip(self.parts, self.tests):
            for j in np.nonzero((vals[:, p] < 0).all(1))[0][:4]:
                test(x[j])

    def prove(self):
        """The steps of a proof of each disjunct, or None."""
        S, found, notes, leaves = self.S, {}, {}, 0
        for p, test in zip(self.parts, self.tests):
            for x in self.plain.attack(self.C[p], self.E[p], self.c0[p], True):
                test(x)
        L, U = S.lo[None], S.hi[None]
        todo = [((), L[0], U[0], *(v[0] for v in self.bound(L, U)))]
        while todo:
            part, todo = todo[-BOXES:], todo[:-BOXES]
            notes.update({b[0]: b[4] for b in part})
            hard = [b for b in part if b[3] <= self.goal]
            leaves += len(part) - len(hard)
            if leaves + len(todo) + 2 * len(hard) > self.max_leaves:
                return None
            if hard:
                more = self.split(hard, found)
                if more is None:
                    return None
                todo += more
        proofs = []
        for d, p in enumerate(self.parts):
            out, stack = [], [()]
            while stack:
                path = stack.pop()
                claims, best = notes[path]
                if best[d] > self.goal:
                    k = p.stop - p.start
                    weights = {} if k == 1 else {
                        "weights": [int(j == claims[d]) for j in range(p.start, p.stop)]}
                    out += [{"ranges": True}, {"backward": [weights]}]
                else:
                    out += found[path]
                    stack += [path + (1,), path + (0,)]
            proofs.append(out)
        return proofs


def least(S, any_of) -> float:
    """The best bound of one claim over the whole box of ``S``, to compare ways to bound."""
    return float(_Halving(S, any_of, 1, lambda x: None).bound(S.lo[None], S.hi[None])[0][0])


def prove(S, any_of, max_leaves: int, test):
    """The steps of a proof that each input of the box of ``S``, a ``Boxes`` or ``Twins``, meets a
    claim of ``any_of`` (as in ``_graph_backward.search``), or ``None``. ``test`` receives inputs
    that may break every claim."""
    return _Halving(S, any_of, max_leaves, test).prove()


def prove_all(S, groups, max_leaves: int, tests):
    """``prove`` for each ``any_of`` of a list, with a test for each: one search for all of them."""
    return _Joint(S, groups, max_leaves, tests).prove()
