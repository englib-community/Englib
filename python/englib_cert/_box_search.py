"""Proofs by halving the box of the inputs, many boxes at a time, for networks with few inputs
(needs numpy): the search behind ``onnx-vnnlib-proof``, on the bounds of ``_graph_backward``.

A box is a leaf when backward bounds from its own ranges prove it; else the signs of a few neurons
are split; else the box is halved. Finding the ranges of a box is what costs most in the checker, so
a few splits on neurons are worth a box. Nothing here is trusted.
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
#: The part of entries that are not 0 from which a matrix is kept as an array.
DENSE = 0.2
#: Rows bounded together, to keep the memory small.
ROWS = 16384


class Boxes(Graph):
    """A graph on many boxes of its input: the entry of each array of bounds starts with the box."""

    def __init__(self, ops, lo, hi):
        super().__init__(ops, lo, hi)
        for i, op in enumerate(self.ops):       # a matrix that is not sparse is quicker as an array
            if op[0] == "affine" and hasattr(op[2], "nnz") and (
                    op[2].nnz > DENSE * np.prod(op[2].shape)):
                self.ops[i] = (op[0], op[1], op[2].toarray(), op[3])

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


def prove(ops, lo, hi, any_of, max_leaves: int, test):
    """The steps of a proof that each input of the box meets a claim of ``any_of`` (pairs as in
    ``_graph_backward.search``), or ``None``."""
    S = Boxes(ops, lo, hi)
    C = np.array([[-float(v) for v in c] for _, c, _, _ in any_of])
    E = np.array([[-float(v) for v in a] for a, _, _, _ in any_of])
    c0 = np.array([float(d) for _, _, d, _ in any_of])
    for x in S.attack(C, E, c0, True):
        test(x)
    found: dict = {}
    todo = [((), S.lo, S.hi)]
    leaves, goal, root = 0, None, None
    while todo:
        # the deepest boxes first, so that the list stays short
        part, todo = todo[-BOXES:], todo[:-BOXES]
        L, U = np.array([p[1] for p in part]), np.array([p[2] for p in part])
        low, up = S.ranges_of(L, U)
        if goal is None:
            top = np.maximum(np.abs(low[-1]), np.abs(up[-1]))[0]
            goal = MARGIN * float((1 + np.abs(c0) + np.abs(C) @ top).max())
        sign = {i: np.zeros((len(part), S.size[S.ops[i][1]])) for i in S.bent}
        best, ds, _, w = S.ascend((C, E, c0), low, up, sign, goal, True)
        last = np.broadcast_to(np.abs(S.last), L.shape)
        if root is None:
            root = float(best[0])
        for n, (path, l, u) in enumerate(part):
            if best[n] > goal:
                one = [[v[n] for v in vs] for vs in (low, up)]
                entry, val = S.write((C, E, c0), *one, {i: d[n] for i, d in ds.items()}, w[n], 6)
                if val > goal / 2:
                    found[path] = [{"ranges": True}, {"backward": [entry]}]
                    leaves += 1
                    continue
            if best[n] > NEAR * min(root, 0.0) and S.bent:
                try:
                    steps = search(ops, l, u, [], any_of, NEURON_LEAVES, test)
                except ValueError as err:
                    if hasattr(err, "disjunct"):        # a solution of the query
                        raise
                    steps = None
                if steps is not None:
                    found[path] = steps
                    leaves += sum("backward" in s for s in steps)
                    continue
            j = int(((last[n] + 1e-9) * (u - l)).argmax())
            v = float(f"{(l[j] + u[j]) / 2:.12g}")
            if leaves + len(todo) + 2 > max_leaves or not l[j] < v < u[j]:
                return None
            found[path] = [{"split": [0, j], "value": v}]
            for side in (1, 0):
                a, b = l.copy(), u.copy()
                (a if side else b)[j] = v
                todo.append((path + (side,), a, b))
    out, stack = [], [()]
    while stack:
        path = stack.pop()
        out += found[path]
        if "split" in found[path][0] and len(found[path]) == 1:
            stack += [path + (1,), path + (0,)]
    return out
