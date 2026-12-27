"""Proofs by halving the box of the inputs, many boxes at a time, for networks with few inputs
(needs numpy): the search behind ``onnx-vnnlib-proof``, on the bounds of ``_graph_backward``.

A box is a leaf when backward bounds from its own ranges prove one of the claims, with the checker's
own slopes; else the signs of a few neurons are split, as long as that works; else the box is halved,
in the input whose halves lack the least. Finding the ranges of a box is what costs most in the
checker, so a good choice of the input is worth several bounds here. Nothing here is trusted.
"""

from __future__ import annotations

import numpy as np

from ._graph_backward import MARGIN, Graph, search

#: The names this module exports: none, it serves onnx_vnnlib_proof_certificate.
__all__ = []

#: Boxes bounded together.
BOXES = 64
#: Leaves of the splits on neurons that may replace a halving.
NEURON_LEAVES = 40
#: These splits are tried when the bound of a box lacks less than this part of what the whole box
#: lacks: a choice that worked on the networks tried.
NEAR = 0.15
#: After this many failures in a row, they wait until as many boxes again have been treated.
FAILURES = 2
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
        for i, op in enumerate(self.ops):
            l, u = self._box(op, low, up)
            low[i + 1], up[i + 1] = np.maximum(low[i + 1], l), np.minimum(up[i + 1], u)
            if op[0] not in ("affine", "add") or (op[0] == "affine" and op[1] == 0):
                continue
            readers = {o[0] for o in self.ops if o[1] == i + 1 and o[0] not in ("affine", "add")}
            if not readers:
                continue
            some = np.ones(low[i + 1].shape, bool)
            if not readers - {"leaky"}:
                some = (low[i + 1] < 0) & (up[i + 1] > 0)
            box, js = np.nonzero(some)
            for k in range(0, len(js), ROWS):
                b, j = box[k:k + ROWS], js[k:k + ROWS]
                at = np.arange(len(j))
                L, U = [v[b] for v in low], [v[b] for v in up]
                for sign, side, best in ((1.0, low, np.maximum), (-1.0, up, np.minimum)):
                    unit = np.zeros((len(j), self.size[i + 1]))
                    unit[at, j] = sign
                    v = sign * self.back(i + 1, unit, 0.0, 0.0, L, U, self.auto)[0]
                    side[i + 1][b, j] = best(side[i + 1][b, j], v)
        return low, up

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


class _Halving:
    """The search of ``prove``."""

    def __init__(self, S, any_of, max_leaves, test):
        self.S, self.any_of, self.max_leaves, self.test = S, any_of, max_leaves, test
        self.C = np.array([[-float(v) for v in c] for _, c, _, _ in any_of])
        self.E = np.array([[-float(v) for v in a] for a, _, _, _ in any_of])
        self.c0 = np.array([float(d) for _, _, d, _ in any_of])
        #: The inputs that are not fixed.
        self.free = np.nonzero(S.hi > S.lo)[0]
        self.goal = 0.0
        #: Boxes treated, failures of neurons in a row, and the count of boxes to wait for.
        self.seen = self.failed = self.wait = 0

    def bound(self, L, U):
        """For the boxes ``L[n], U[n]``: the best bound of one claim, with the checker's own slopes;
        this claim; and the sizes of the coefficients of the inputs in it."""
        S, n, k = self.S, len(L), len(self.c0)
        low, up = S.ranges_of(L, U)
        if not self.goal:
            top = np.maximum(np.abs(low[-1]), np.abs(up[-1]))[0]
            self.goal = MARGIN * float((1 + np.abs(self.c0) + np.abs(self.C) @ top).max())
        low, up = ([np.repeat(v, k, 0) for v in side] for side in (low, up))
        C, E, c = np.tile(self.C, (n, 1)), np.tile(self.E, (n, 1)), np.tile(self.c0, n)
        vals, xs = S.back(S.top, C, E, c, low, up, S.auto)
        vals, last = vals.reshape(n, k), np.abs(S.last).reshape(n, k, -1)
        best = vals.argmax(1)
        self.look(np.concatenate([(L + U) / 2, xs.reshape(n, k, -1)[np.arange(n), best]]))
        return vals.max(1), best, last[np.arange(n), best]

    def look(self, x):
        """Tries the inputs where every claim looks broken."""
        vals = self.c0 + self.S.run(x)[-1] @ self.C.T + x @ self.E.T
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
        if not self.S.bent or val <= NEAR * min(root, 0.0) or self.seen < self.wait:
            return None
        try:
            steps = search(None, l, u, [], self.any_of, NEURON_LEAVES, self.test,
                           graph=self.S.on(l, u))
        except ValueError as err:
            if hasattr(err, "disjunct"):        # a solution of the query
                raise
            steps = None
        self.failed = self.failed + 1 if steps is None else 0
        if self.failed >= FAILURES:
            self.wait = 2 * self.seen
        return steps

    def leaf(self, claim):
        """The steps that prove a box by one claim."""
        k = len(self.c0)
        weights = {} if k == 1 else {"weights": [int(j == claim) for j in range(k)]}
        return [{"ranges": True}, {"backward": [weights]}]

    def prove(self):
        """The steps of a proof, or None."""
        S, found, leaves = self.S, {}, 0
        for x in S.attack(self.C, self.E, self.c0, True):
            self.test(x)
        L, U = S.lo[None], S.hi[None]
        todo = [((), L[0], U[0], *(v[0] for v in self.bound(L, U)))]
        root = float(todo[0][3])
        while todo:
            # the deepest boxes first, so that the list stays short
            part, todo, hard = todo[-BOXES:], todo[:-BOXES], []
            for box in part:
                path, l, u, val, claim, _ = box
                self.seen += 1
                steps = self.leaf(claim) if val > self.goal else self.neurons(l, u, val, root)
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


def prove(S, any_of, max_leaves: int, test):
    """The steps of a proof that each input of the box of ``S``, a ``Boxes``, meets a claim of
    ``any_of`` (as in ``_graph_backward.search``), or ``None``. ``test`` receives inputs that may
    break every claim."""
    return _Halving(S, any_of, max_leaves, test).prove()
