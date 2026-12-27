"""The best bound that the lines below and above the ReLUs of a small network can give, by linear
programming (needs scipy): the search behind ``net-graph-proof`` uses it where its steps of ascent
are not enough, as in the networks that stand for a formula of propositional logic.

The linear program has the values of all the nodes as variables, an equation for each affine map or
sum, and the lines of each ReLU as inequalities. The multipliers of the solution are a proof of the
bound: those of a ReLU's lines give the slope that the checker takes there, and those of the claims
their weights. Nothing here is trusted: the checker computes the bound again from the slopes.
"""

from __future__ import annotations

import numpy as np

#: The names this module exports: none, it serves the search of _graph_backward.
__all__ = []

#: The networks taken have at most so many ReLUs and inputs, and entries in their matrices.
LP_SIZE, LP_ENTRIES = 1200, 200000
#: The price of a sign that is broken there, relative to the size of the claims.
BROKEN = 1000.0


class Relaxed:
    """The best bound that the lines of the ReLUs can give, by linear programming (needs scipy; None
    without it): for small networks of affine maps, sums and ReLUs. The multiplier of the equation
    of a ReLU's input is the slope that the checker takes for it."""

    def __init__(self, S):
        from scipy.optimize import linprog
        from scipy.sparse import csr_matrix, eye
        self.S, self.linprog, self.matrix = S, linprog, csr_matrix
        # the variables: the entries of all nodes, then the bound
        self.at = np.cumsum([0] + S.size)
        n = self.n = self.at[-1] + 1
        rows, cols, vals, right, top = [], [], [], [], 0
        for i, op in enumerate(S.ops):
            m, a = S.size[i + 1], self.at[op[1]]
            if op[0] == "leaky":
                continue
            one = eye(m, format="coo")
            block = csr_matrix(op[2]).tocoo() if op[0] == "affine" else one
            parts = [(one, self.at[i + 1], 1.0), (block, a, -1.0)]
            if op[0] == "add":
                parts.append((one, self.at[op[2]], -1.0))
            for part, k, f in parts:
                rows.append(part.row + top)
                cols.append(part.col + k)
                vals.append(f * part.data)
            right.append(op[3] if op[0] == "affine" else np.zeros(m))
            top += m
        self.eq = csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                             (top, n + 1))
        self.right = np.concatenate(right)

    @classmethod
    def of(cls, S):
        """For ``S``, or None if it is not of this kind, or too large."""
        size = sum(S.size[i + 1] for i in S.bent) + len(S.lo)
        entries = sum(op[2].nnz if hasattr(op[2], "nnz") else op[2].size
                      for op in S.ops if op[0] == "affine")
        if S.prec is not None or size > LP_SIZE or entries > LP_ENTRIES or any(
                op[0] not in ("affine", "add") and (op[0] != "leaky" or not 0 <= op[2] <= 1)
                for op in S.ops):
            return None
        try:
            return cls(S)
        except ImportError:
            return None

    def solve(self, goal, low, up, sign):
        """The bound for the claims ``goal`` and these ranges, with the splits ``sign``; its slopes
        and weights; an input; and what the lines of each ReLU leave open there, by operation. None
        if the solver fails."""
        S, (C, E, c) = self.S, goal
        C, E, c = np.atleast_2d(C), np.atleast_2d(E), np.atleast_1d(c)
        # the last two variables: how much the signs assumed are broken, at a high price, so that
        # the problem has a solution when no input has them; and the bound
        n = self.n + 1
        lo, hi = (np.concatenate([*v, [w, np.inf]]) for v, w in ((low, 0.0), (up, np.inf)))
        lo[-1] = -np.inf
        rows, cols, vals, right, own = [], [], [], [], {}
        top = 0

        def add(b, *terms):
            nonlocal top
            for k, v in terms:
                rows.append(np.arange(top, top + len(b)))
                cols.append(np.broadcast_to(k, b.shape))
                vals.append(np.broadcast_to(v, b.shape))
            right.append(b)
            top += len(b)

        for i in S.bent:
            s, a = S.ops[i][1:3]
            l, u, m, start = low[s], up[s], sign[i], top
            z, y = self.at[s] + np.arange(len(l)), self.at[i + 1] + np.arange(len(l))
            un, zero = (l < 0) & (u > 0), np.zeros(len(l))
            chord = (u - a * l) / np.where(un, u - l, 1.0)
            add(zero[un], (z[un], 1.0), (y[un], -1.0))
            add(zero[un], (z[un], a), (y[un], -1.0))
            add(((a - chord) * l)[un], (y[un], 1.0), (z[un], -chord[un]))
            for part, k in (((l >= 0), 1.0), ((u <= 0) & (l < 0), a)):
                add(zero[part], (y[part], 1.0), (z[part], -k))
                add(zero[part], (y[part], -1.0), (z[part], k))
            for part, k, side in ((m > 0, -1.0, lo), (m < 0, 1.0, hi)):
                add(zero[part], (z[part], k), (n - 2, -1.0))
                side[z[part]] = -np.inf if k < 0 else np.inf
            lo[y], hi[y] = -np.inf, np.inf
            own[i] = start, top
        lines = top
        for k in range(len(c)):
            add(np.array([-c[k]]), *((j + self.at[-2], C[k, j]) for j in np.nonzero(C[k])[0]),
                *((j, E[k, j]) for j in np.nonzero(E[k])[0]), (n - 1, -1.0))
        A = self.matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                        (top, n))
        cost = np.zeros(n)
        cost[-1], cost[-2] = 1, BROKEN * (1 + np.abs(c).max())
        got = self.linprog(cost, A_ub=A, b_ub=np.concatenate(right), A_eq=self.eq, b_eq=self.right,
                           bounds=np.stack([lo, hi], 1), method="highs")
        if got.status != 0:
            return None
        w = np.maximum(-got.ineqlin.marginals[lines:], 0)
        ends = got.lower.marginals + got.upper.marginals
        slopes, gaps, seen = {}, {}, set()
        for i, (start, end) in own.items():
            s, a = S.ops[i][1:3]
            at = slice(self.at[s], self.at[s + 1])
            slopes[i] = -np.asarray(A[start:end].T @ got.ineqlin.marginals[start:end]).ravel()[at]
            if s not in seen:                   # what the ends of the range pass on, once
                slopes[i] = slopes[i] - ends[at]
                seen.add(s)
            z, y = got.x[at], got.x[self.at[i + 1]:self.at[i + 2]]
            gaps[i] = np.abs(y - np.where(z > 0, z, a * z))
        return got.fun, slopes, w / max(w.sum(), 1e-300), got.x[:len(S.lo)], gaps
