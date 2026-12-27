"""Backward linear bounds of network graphs, in floating point (needs numpy; scipy keeps large
sparse layers small): the search behind ``net-graph-proof``.

The method is that of ``_backward`` on a graph of operations: a linear form in the output is carried
back to the input. An affine map gives its rows, a sum passes its coefficients to both terms, a
(leaky) ReLU is replaced by a line below it, a maximum by one of its entries or by its bound, a
smooth function by a line or by its box, a product of two nodes by a plane, and a softmax by planes
or by its box. Nothing here is trusted: the checker computes every bound again.
"""

from __future__ import annotations

import copy

import numpy as np

from ._backward import (BATCH, DECAY, LONG_DECAY, LONG_STEPS, MARGIN, MOVES, RATE, STARTS, STEPS)
from ._graph_functions import (lines as _function_lines, mul_const, planes, softmax_error,
                               square_const)
from ._relaxed import Relaxed


#: The names this module exports: none, it serves net_graph_proof_certificate.
__all__ = []

#: The operations known by the box of their output.
_SMOOTH = ("sigmoid", "tanh", "softmax", "exp", "recip", "sin", "cos")

#: With smooth functions or products and at most this many inputs, a proof halves the input box.
FEW_INPUTS = 8

#: Linear programming (``_relaxed``) is given up after LP_TRIES nodes when it proved less than the
#: part LP_WORTH of the leaves that no hint gave: the steps of ascent are quicker where they do as
#: well.
LP_TRIES, LP_WORTH = 500, 0.8

#: Walks through the corners of the box in search of a counterexample, and their steps: at most
#: WALK, or the work of WALK_WORK products, and not at all below WALK_LEAST. A change is not
#: undone for TABU steps, or up to twice as many.
WALKS, WALK, WALK_WORK, WALK_LEAST, TABU = 4, 1000, 1e10, 50, 5

#: The slope of the line below a ReLU changes where its input goes as far below 0 as above. Up to
#: this part of its range from there it is a tie, which the rounding decides.
TIE = 1e-5

#: What a cut on a maximum is worth when its coefficient is above 0 (it is then replaced by one
#: of its entries), relative to one below 0: a choice that gave few leaves on the networks tried.
WON = 0.1


#: The part of entries that are not 0 from which a matrix is kept as an array, and the number of
#: entries up to which it always is: quicker than a sparse one.
DENSE, SMALL = 0.2, 10000


def _matrix(rows, n):
    """A matrix from sparse rows: sparse when most entries are 0 and scipy is installed."""
    i = [k for k, row in enumerate(rows) for _ in row]
    j = [p[0] for row in rows for p in row]
    v = [float(p[1]) for row in rows for p in row]
    try:
        from scipy.sparse import csr_matrix
    except ImportError:
        csr_matrix = None
    if csr_matrix is None or len(rows) * n <= SMALL or len(v) > DENSE * len(rows) * n:
        W = np.zeros((len(rows), n))
        np.add.at(W, (np.array(i, int), np.array(j, int)), v)
        return W
    return csr_matrix((v, (i, j)), shape=(len(rows), n))


def _count(W):
    return W.nnz if hasattr(W, "nnz") else W.size


def _times(A, W):
    """``A @ W`` for a dense ``A``, dense."""
    return np.asarray((W.T @ A.T).T)


def _smooth(kind, x, n=None):
    if kind == "exp":
        return np.exp(np.clip(x, -700, 700))
    if kind == "recip":
        return 1 / x
    if kind in ("sin", "cos"):
        return np.sin(x) if kind == "sin" else np.cos(x)
    if kind == "sigmoid":
        return 1 / (1 + np.exp(-x))
    if kind == "tanh":
        return np.tanh(x)
    r = x.reshape(x.shape[:-1] + (-1, n))
    e = np.exp(r - r.max(-1, keepdims=True))
    return (e / e.sum(-1, keepdims=True)).reshape(x.shape)


def _sig_below(l, u):
    """``sigBelow`` of the checker, without its rounding: slopes and constants of lines below the
    sigmoid on ``[l, u]``."""
    def sig(z):
        return 1 / (1 + np.exp(-np.clip(z, -700, 700)))

    def tangent(t, z):
        p = sig(t)
        return p + p * (1 - p) * (z - t)

    l, u = np.broadcast_arrays(l, u)
    sl, su = sig(l), sig(u)
    chord = np.where(u > l, (su - sl) / np.maximum(u - l, 1e-300), 0.0)
    a = np.maximum(l, -u)
    touches = tangent(a, u) <= su           # the line through the upper end touches after l
    lo, hi = np.broadcast_to(a, sl.shape).copy(), np.zeros(sl.shape)
    for _ in range(12):
        m = (lo + hi) / 2
        ok = tangent(m, u) <= su
        lo, hi = np.where(ok, m, lo), np.where(ok, hi, m)
    t = np.where(l >= 0, 0.0, np.where(u <= 0, (l + u) / 2, np.where(touches, lo, l)))
    s = np.where((l >= 0) | ((u > 0) & ~touches), chord, sig(t) * (1 - sig(t)))
    e = np.minimum(u, 0)
    left = np.minimum(tangent(t, l) - s * l, tangent(t, e) - s * e)
    return s, np.where(l >= 0, np.minimum(sl - s * l, su - s * u),
                       np.where(u > 0, np.minimum(left, su - s * u), left))


def _lines(kind, l, u):
    """``sigLines`` and the others of the checker: slopes and constants, below and above."""
    if kind not in ("sigmoid", "tanh"):
        return _function_lines(np, kind, l, u)
    k = 2 if kind == "tanh" else 1
    (a, b), (c, d) = _sig_below(k * l, k * u), _sig_below(-k * u, -k * l)
    d = 1 - d
    return (a, b, c, d) if k == 1 else (4 * a, 2 * b - 1, 4 * c, 2 * d - 1)


class Graph:
    """A network graph and its input box in floating point. ``ops`` are those of ``_expand``."""

    def __init__(self, ops, lo, hi, run=None):
        """``run``, for a network run in floating point: its precisions (``_precisions``) and the
        boxes of its nodes, rounding included (or None: computed here), then the declared
        accuracies of the library's functions, by their names (None: known by the box only)."""
        self.prec = self.boxes = None
        lib = {"sigmoid": 0.0, "tanh": 0.0, "exp": 0.0, "sin": 0.0, "cos": 0.0}
        if run is not None:
            lib = {k: None if run[2][k] is None else float(run[2][k]) for k in lib}
            self.prec = [None if f is None else [float(v) for v in f] for f in run[0]]
            if run[1] is not None:
                self.boxes = [[np.array([float(v) for v in side]) for side in box]
                              for box in run[1]]
        self.lib = lib
        #: Bounds on the rounding errors of each operation (None: exact, or known by its box).
        self.err = [None] * len(ops)
        self.lo = np.array([float(v) for v in lo])
        self.hi = np.array([float(v) for v in hi])
        self.size, self.ops = [len(self.lo)], []
        for op in ops:
            kind, s = op[0], op[1]
            n = self.size[s]
            if kind == "affine":
                self.ops.append((kind, s, _matrix(op[2], n), np.array([float(b) for b in op[3]])))
                n = len(op[2])
            elif kind == "relu":
                self.ops.append(("leaky", s, 0.0))
            elif kind == "leaky":
                self.ops.append((kind, s, float(op[2])))
            elif kind in ("add", "mul"):
                self.ops.append((kind, s, op[2]))
            elif kind == "softmax":
                self.ops.append((kind, s, op[2] if len(op) > 2 else n))
            elif kind == "max":
                width = max(len(g) for g in op[2])      # short groups repeat an entry
                self.ops.append((kind, s, np.array([list(g) + [g[0]] * (width - len(g))
                                                    for g in op[2]])))
                n = len(op[2])
            else:
                self.ops.append((kind, s))
            self.size.append(n)
        self.top = len(self.ops)
        #: The operations with a slope per entry.
        self.bent = [i for i, op in enumerate(self.ops) if op[0] == "leaky"]
        self.pools = [i for i, op in enumerate(self.ops) if op[0] == "max"]
        #: The products and the squares, with a parameter per output that chooses the slopes.
        self.products = [i for i, op in enumerate(self.ops) if op[0] in ("mul", "square")]
        #: The functions of one variable with lines, and the softmaxes with planes.
        self.curves = [i for i, op in enumerate(self.ops)
                       if op[0] == "recip" or lib.get(op[0]) is not None]
        self.softs = [i for i, op in enumerate(self.ops) if op[0] == "softmax" and (
            self.prec is None or (lib["exp"] is not None and run[2].get(None, True)))]
        self._softs = self.softs
        #: The operations with a factor per output.
        self.mixed = self.pools + self.curves + self.softs
        self._memo: dict = {}
        #: What rounding adds to the boxes of the smooth operations, at the root.
        self.extra: dict = {}
        #: The ranges found, by box: the disjuncts of a property often have the same one.
        self._found: dict = {}
        #: Steps of ascent done.
        self.steps = 0

    def on(self, lo, hi):
        """The same graph on another box of its input (its boxes are not those of ``run``)."""
        S = copy.copy(self)
        S.lo, S.hi = (np.array([float(v) for v in side]) for side in (lo, hi))
        S.boxes, S.err, S._memo, S.softs = None, [None] * len(self.ops), {}, self._softs
        S.mixed, S.steps = S.pools + S.curves + S.softs, 0
        return S

    def _more(self, e, M):
        """An error ``e`` of a value at most ``M``, with the rounding of an output."""
        out = self.prec[2]
        return e if out is None else e + out[0] * (M + e) + out[1]

    def error(self, op, low, up):
        """Bounds on the rounding errors of an operation (``errF`` of the checker)."""
        kind, s = op[0], op[1]
        if self.prec is None or kind in ("max",) + _SMOOTH or (kind == "leaky" and op[2] in (0, 1)):
            return None
        prod, (u, eta, _), _ = self.prec
        l, h = low[s], up[s]
        if kind in ("mul", "square"):
            M = np.maximum(*(np.abs(v) for v in self.box(op, low, up)))
            return self._more(u * M + eta, M)
        if kind == "affine":
            M = abs(op[2]) @ np.maximum(np.abs(l), np.abs(h)) + np.abs(op[3])
            n = np.asarray((op[2] != 0).sum(1)).ravel()
            pu, pe = (0.0, 0.0) if prod is None else prod[:2]
            P = 1 / (1 - n * u)
            e = n * u * P * ((1 + pu) * M + n * pe) + n * P * eta + pu * M + n * pe
            return self._more(e, M)
        if kind == "add":
            l, h = l + low[op[2]], h + up[op[2]]
            M = np.maximum(np.abs(l), np.abs(h))
        else:
            M = np.abs(op[2] * np.minimum(l, 0))
        e = self._more(u * M + eta, M)
        return np.where(l < 0, e, 0.0) if kind == "leaky" else e

    def slack(self, i, low, up):
        """What rounding adds to the exact box of the output of operation ``i``."""
        op = self.ops[i]
        if i in self.softs:
            return self.soft_error(i, low[op[1]], up[op[1]])
        e = self.error(op, low, up)
        return self.extra.get(i, 0.0) if e is None else e

    def spread(self, kind, l, u):
        """What the errors of a function of one variable, as run, move its lines apart by."""
        if self.prec is None:
            return 0.0
        r, eta = self.prec[1][:2]
        if kind == "recip":
            M = np.maximum(np.abs(1 / l), np.abs(1 / u))
            return self._more(r * M + eta, M)
        M = np.exp(u) if kind == "exp" else 1.0
        return self._more(self.lib[kind] * (r * M + eta), M)

    def planes(self, i, l, u, low, up):
        """The planes of the softmax ``i`` over the box of its input, its output in ``[low,
        up]``."""
        old = self._memo.get(i)
        if old is None or any(a is not b for a, b in zip(old[0], (l, u, low, up))):
            e = self.soft_error(i, l, u)
            a, b, c, d = planes(np, self.ops[i][2], l, u, low - e, up + e)
            if np.ndim(e):
                e = e.reshape(e.shape[:-1] + b.shape[-2:])
            old = self._memo[i] = ((l, u, low, up), (a, b - e - 1e-10, c, d + e + 1e-10))
        return old[1]

    def soft_error(self, i, l, u):
        """Bounds on the errors of the entries of the softmax ``i`` as run, those of the checker
        where its conditions hold."""
        if self.prec is None:
            return 0.0
        return softmax_error(np, self.ops[i][2], l, u, self.lib["exp"], *self.prec[1:])

    @staticmethod
    def middle(i, A, l, u, m=None, v=None):
        """The slopes that the checker takes for a square, or for a product, when none is given."""
        return A * (l + u) if m is None else (A * (m + v) / 2, A * (l + u) / 2)

    @staticmethod
    def bent_by(A, t, l, u, m=None, v=None):
        """The slopes of a product between those of the two planes of McCormick, by ``t`` in
        ``[0, 1]``; for a square, that of the tangent at a point of ``[l, u]``, or the chord."""
        if m is None:
            return np.where(A >= 0, 2 * A * (l + t * (u - l)), A * (l + u))
        return (A * np.where(A >= 0, t * m + (1 - t) * v, t * v + (1 - t) * m),
                A * (t * l + (1 - t) * u))

    def curve(self, i, l, u):
        """The lines of the function ``i`` over the box of its input."""
        old = self._memo.get(i)
        if old is None or old[0] is not l or old[1] is not u:
            a, b, c, d = _lines(self.ops[i][0], l, u)
            # the errors, and what the checker rounds
            e = self.spread(self.ops[i][0], l, u) + 1e-11 * (1 + np.abs(l) + np.abs(u))
            old = self._memo[i] = (l, u, (a, b - e, c, d + e))
        return old[2]

    def box(self, op, low, up):
        """The box of an operation's output, from those of the nodes before it (``GOp.box``)."""
        kind, s = op[0], op[1]
        l, u = low[s], up[s]
        if kind == "affine":
            W, b = op[2], op[3]
            c, r = (l + u) / 2, (u - l) / 2
            mid, wide = W @ c + b, abs(W) @ r
            return mid - wide, mid + wide
        if kind == "leaky":
            a = op[2]
            fl, fu = (np.where(v >= 0, v, a * v) for v in (l, u))
            if a >= 0:
                return fl, fu
            return np.where((l < 0) & (u > 0), 0.0, np.minimum(fl, fu)), np.maximum(fl, fu)
        if kind == "add":
            return l + low[op[2]], u + up[op[2]]
        if kind == "max":
            return l[op[2]].max(-1), u[op[2]].max(-1)
        if kind == "mul":
            p, q = low[op[2]], up[op[2]]
            ends = np.stack([l * p, l * q, u * p, u * q])
            return ends.min(0), ends.max(0)
        if kind == "square":
            ends = np.stack([l * l, u * u])
            return np.where((l < 0) & (u > 0), 0.0, ends.min(0)), ends.max(0)
        if kind == "recip":
            if ((l <= 0) & (u >= 0)).any():
                raise ValueError("a reciprocal of a range that holds 0")
            return 1 / u, 1 / l
        if kind in ("sin", "cos"):
            a, b, c, d = _function_lines(np, kind, l, u, flat=True)
            return np.maximum(b, -1), np.minimum(d, 1)
        if kind == "softmax":
            el, eu = (np.exp(np.clip(v, -700, 700)).reshape(-1, op[2]) for v in (l, u))
            return tuple((a / (a + b.sum(-1, keepdims=True) - b)).ravel()
                         for a, b in ((el, eu), (eu, el)))
        return _smooth(kind, l), _smooth(kind, u)

    @staticmethod
    def lines(A, a, l, u, alpha=None):
        """The factor of ``A`` in the slope of a leaky ReLU, and where a parameter chooses it."""
        chord = (u - a * l) / np.maximum(u - l, 1e-300)
        un = (l < 0) & (u > 0)
        free = un & ((A >= 0) == (a <= 1))
        one = (-l < u).astype(float) if alpha is None else alpha
        slope = np.where(l >= 0, 1.0, np.where(~un, a, np.where(free, a + (1 - a) * one, chord)))
        return slope, free

    @staticmethod
    def const(A, d, a, l, u):
        """``leakyConst`` of the checker, and the ``z`` that gives it."""
        l, u, zero, A, d = np.broadcast_arrays(l, u, np.clip(0.0, l, u), A, d)
        pts = np.stack([l, u, zero])
        vals = A * np.where(pts >= 0, pts, a * pts) - d * pts
        pick = vals.argmin(0)[None]
        return np.take_along_axis(vals, pick, 0)[0], np.take_along_axis(pts, pick, 0)[0]

    @staticmethod
    def weights(lg, ug):
        """``maxWeights`` of the checker, for groups along the last axis."""
        w = np.zeros(lg.shape)
        w[..., 0] = 1
        L, U = lg[..., 0], ug[..., 0]
        for j in range(1, lg.shape[-1]):
            lo, hi = lg[..., j], ug[..., j]
            s = np.where(U <= lo, 1.0, np.where(hi <= L, 0.0, (hi - L) / np.maximum(
                (hi - L) - (lo - U), 1e-300)))
            w[..., :j] *= (1 - s)[..., None]
            w[..., j] = s
            L, U = np.maximum(L, lo), np.maximum(U, hi)
        return w

    @staticmethod
    def max_const(A, w, lg, ug):
        """``maxConst`` of the checker for the slopes ``A w``, and the entries and the maximum that
        give it."""
        d = A[..., None] * w
        t = np.where(-d >= 0, -d * lg, -d * ug)
        e = A[..., None] - d
        vals = t.sum(-1)[..., None] - t + np.where(e >= 0, e * lg, e * ug)
        p = vals.argmin(-1)[..., None]
        z = np.where(-d >= 0, lg, ug)               # where the terms are least, for this maximum
        top = np.take_along_axis(np.where(e >= 0, lg, ug), p, -1)
        np.put_along_axis(z, p, top, -1)
        return np.take_along_axis(vals, p, -1)[..., 0], z, top[..., 0]

    def back(self, top, C, E, c, low, up, slope, keep=None, factor=None, bend=None):
        """Lower bounds of ``c + C · (node top) + E · (input)`` for each row, and the inputs that
        give them. ``slope(i, A, a, l, u)`` gives the slopes at operation ``i``; ``keep`` receives,
        for each operation that is not affine, what the ascent needs; ``factor(i, A)`` gives the
        factors of the lines above the maxima and around the curves (1 by default) and of the planes
        of a softmax (0 by default); ``bend(i, A, *box)`` gives the slopes of a product or a
        square."""
        bend = bend or self.middle
        form = {top: C}
        n = len(C)
        for i in range(top - 1, -1, -1):
            A = form.pop(i + 1, None)
            if A is None:
                continue
            op = self.ops[i]
            kind, s = op[0], op[1]
            l, u = low[s], up[s]
            if self.err[i] is not None:
                c = c - np.abs(A) @ self.err[i]
                if keep is not None:
                    keep["sign", i] = np.sign(A)
            if kind == "affine":
                c, B = c + A @ op[3], _times(A, op[2])
            elif kind == "leaky":
                B = slope(i, A, op[2], l, u)
                k, z = self.const(A, B, op[2], l, u)
                c = c + k.sum(-1)
                if keep is not None:
                    keep[i] = (A, B, z)
            elif kind == "add":
                form[op[2]] = form.get(op[2], 0) + A
                B = A
            elif kind == "max":
                g = op[2]
                lg, ug = (np.broadcast_to(v, (n, v.shape[-1]))[:, g] for v in (l, u))
                j = lg.argmax(-1)
                at = np.take_along_axis(np.broadcast_to(g, lg.shape), j[..., None], -1)[..., 0]
                rival = np.where(np.broadcast_to(g, lg.shape) == at[..., None], -np.inf, ug).max(-1)
                exact = (A >= 0) | (rival <= lg.max(-1))
                line = self.weights(lg, ug)
                f = np.ones(A.shape) if factor is None else factor(i, A)
                w = np.where(exact[..., None], 0.0, line * f[..., None])
                k, z, top_z = self.max_const(A, w, lg, ug)
                B = np.zeros((n, self.size[s]))
                np.add.at(B, (np.arange(n)[:, None], at), np.where(exact, A, 0.0))
                np.add.at(B, (np.arange(n)[:, None, None], np.broadcast_to(g, lg.shape)),
                          A[..., None] * w)
                c = c + np.where(exact, 0.0, k).sum(-1)
                if keep is not None:
                    keep[i] = (at, exact, w, A, line, z, top_z)
            elif kind == "mul":
                m, v = low[op[2]], up[op[2]]
                B, D = bend(i, A, l, u, m, v)
                k, x, y = mul_const(np, A, B, D, l, u, m, v)
                c = c + k.sum(-1)
                form[op[2]] = form.get(op[2], 0) + D
                if keep is not None:
                    keep[i] = (A, B, D, x, y)
            elif kind == "square":
                B = bend(i, A, l, u)
                k, x = square_const(np, A, B, l, u)
                c = c + k.sum(-1)
                if keep is not None:
                    keep[i] = (A, B, x)
            elif i in self.softs and factor is not None:
                f = factor(i, A)
                R, N = A.shape[:-1], op[2]
                p, a, q, b = self.planes(i, l, u, low[i + 1], up[i + 1])
                M, end = (A * f).reshape(R + (-1, N)), np.where(A >= 0, low[i + 1], up[i + 1])
                over = np.where(M >= 0, M, 0.0)
                c = c + ((A - A * f) * end).sum(-1) + (over * a + (M - over) * b).sum((-1, -2))
                B = (np.einsum("...ri,...rij->...rj", over, p)
                     + np.einsum("...ri,...rij->...rj", M - over, q)).reshape(A.shape)
                if keep is not None:
                    keep[i] = (A, f, (p, a, q, b), end)
            elif i in self.curves:
                f = np.ones(A.shape) if factor is None else factor(i, A)
                la, lb, ua, ub = self.curve(i, l, u)
                B, end = A * f, np.where(A >= 0, low[i + 1], up[i + 1])
                m, k = np.where(A >= 0, la, ua), np.where(A >= 0, lb, ub)
                c = c + (B * k + (A - B) * end).sum(-1)
                if keep is not None:
                    keep[i] = (A, f, m, k, end)
                B = B * m
            else:
                c = c + np.where(A >= 0, A * low[i + 1], A * up[i + 1]).sum(-1)
                if keep is not None:
                    keep[i] = np.where(A >= 0, low[i + 1], up[i + 1])
                continue
            form[s] = form.get(s, 0) + B
        A = form.get(0, 0) + E
        self.last = A
        x = np.where(A >= 0, low[0], up[0])
        return c + (A * x).sum(-1), np.broadcast_to(x, (n, len(self.lo)))

    def auto(self, i, A, a, l, u):
        """``leakySlope`` of the checker."""
        return A * self.lines(A, a, l, u)[0]

    def ranges(self):
        """The boxes of the nodes as the checker finds them: interval propagation, then
        ``ranges``."""
        key = None if self.prec is not None else (self.lo.tobytes(), self.hi.tobytes())
        if key in self._found:
            low, up, self.softs, self.mixed, self.err = self._found[key]
            return list(low), list(up)
        if self.boxes is not None:
            low, up = ([box[side] for box in self.boxes] for side in (0, 1))
        else:
            low, up = [self.lo], [self.hi]
            for op in self.ops:
                l, u = self.box(op, low, up)
                e = self.slack(len(low) - 1, low, up)
                low.append(l - e)
                up.append(u + e)
        self.softs = [i for i in self.softs if np.isfinite(self.slack(i, low, up)).all()]
        self.mixed = self.pools + self.curves + self.softs
        self.err = [self.error(op, low, up) for op in self.ops]
        self._narrow(low, up)
        if self.softs:
            self._narrow(low, up, lambda i, A: np.ones(A.shape))
        if key is not None:
            self._found.clear()
            self._found[key] = (list(low), list(up), self.softs, self.mixed, self.err)
        return low, up

    def prefix(self):
        """The steps of a proof that narrow the boxes as ``ranges`` does: once, and once more with
        the planes of the softmaxes, if there are any."""
        steps: list = [{"ranges": True}]
        if self.softs:
            steps.append({"ranges": True, "slopes": [
                {"op": i, "entries": list(range(self.size[i + 1])),
                 "values": [1] * self.size[i + 1]} for i in self.softs]})
        return steps

    def _narrow(self, low, up, factor=None):
        """The boxes narrowed node by node (``GraphProof.ranges``)."""
        for i, op in enumerate(self.ops):
            if self.boxes is not None and op[0] in _SMOOTH and i not in self.softs:
                continue                    # its first box, a little wider than the checker's
            l, u = self.box(op, low, up)
            self.err[i] = self.error(op, low, up)
            e = self.slack(i, low, up)
            l, u = l - e, u + e
            low[i + 1], up[i + 1] = np.maximum(low[i + 1], l), np.minimum(up[i + 1], u)
            if op[0] not in ("affine", "add", "mul") or (op[0] == "affine" and op[1] == 0):
                continue                    # an affine map of the input: its interval is exact
            readers = {o[0] for o in self.ops if o[0] not in ("affine", "add")
                       and (o[1] == i + 1 or (o[0] == "mul" and o[2] == i + 1))}
            if readers - {"leaky"}:
                js = np.arange(self.size[i + 1])
            elif readers:
                js = np.nonzero((low[i + 1] < 0) & (up[i + 1] > 0))[0]
            else:
                continue
            for part in np.array_split(js, max(1, len(js) // 256)):
                if len(part):
                    unit = np.zeros((len(part), self.size[i + 1]))
                    unit[np.arange(len(part)), part] = 1
                    v = self.back(i + 1, np.concatenate([unit, -unit]), 0.0, 0.0, low, up,
                                  self.auto, None, factor)[0]
                    low[i + 1][part] = np.maximum(low[i + 1][part], v[:len(part)])
                    up[i + 1][part] = np.minimum(up[i + 1][part], -v[len(part):])

    def ascend(self, goals, low, up, sign, goal, mix, steps=STEPS, decay=DECAY, first=None):
        """The best bounds found for a batch of nodes of the tree, with their slopes, coefficients
        and weights (``Backward.ascend`` on a graph). ``first``: where to start from, the factors of
        the lines below the ReLUs by operation (NaN: the usual choice)."""
        C0, E0, c0 = goals
        n = next((len(v) for v in low if v.ndim == 2), len(C0))
        par = {}
        for i in self.bent:
            s = self.ops[i][1]
            shape = (n, self.size[s])
            par["a", i] = np.broadcast_to((up[s] > -low[s]).astype(float), shape).copy()
            par["b", i] = np.zeros(shape)
            if first and i in first:
                par["a", i] = np.where(np.isnan(first[i]), par["a", i], np.clip(first[i], 0, 1))
        for i in self.mixed:
            par["f", i] = np.ones((n, self.size[i + 1]))
        for i in self.products:
            par["m", i] = np.full((n, self.size[i + 1]), 0.5)
        if mix:
            par["w", 0] = np.full((n, len(c0)), 1.0 / len(c0))
        m1 = {key: np.zeros_like(v) for key, v in par.items()}
        m2 = {key: np.zeros_like(v) for key, v in par.items()}

        def slope(i, A, a, l, u):
            return A * self.lines(A, a, l, u, par["a", i])[0] - sign[i] * par["b", i]

        def bend(i, A, *box):
            return self.bent_by(A, par["m", i], *box)

        def at(i):                          # where the coefficients are in what is kept
            return 3 if i in self.pools else 0

        best, slopes, coefs, weights, size, rate = None, {}, {}, None, {}, RATE
        for t in range(1, steps + 1):
            w = par.get(("w", 0))
            C, E, c = (w @ C0, w @ E0, w @ c0) if mix else (C0, E0, c0)
            keep: dict = {}
            val, x = self.back(self.top, C, E, c, low, up, slope, keep,
                               lambda i, A: par["f", i], bend)
            bent = {i: keep[i] for i in self.bent if i in keep}
            if best is None:
                best, weights = val.copy(), w
                coefs = {i: v[0].copy() for i, v in bent.items()}
                slopes = {i: v[1].copy() for i, v in bent.items()}
                for i in self.mixed + self.products:
                    if i in keep:
                        coefs[i] = keep[i][at(i)].copy()
                        slopes[i] = par["m" if i in self.products else "f", i].copy()
                size = {("b", i): 0.4 * np.abs(v[0]).max(-1, keepdims=True)
                        for i, v in bent.items()}
            else:
                win = val > best
                best = np.where(win, val, best)
                for i, v in bent.items():
                    coefs[i][win], slopes[i][win] = v[0][win], v[1][win]
                for i in self.mixed + self.products:
                    if i in keep:
                        coefs[i][win] = keep[i][at(i)][win]
                        slopes[i][win] = par["m" if i in self.products else "f", i][win]
                if mix:
                    weights = np.where(win[:, None], w, weights)
            self.steps += 1
            if (best > goal).all() or t == steps:
                break
            grad, der = {}, [x]             # the derivative of the bound in each coefficient
            for i, op in enumerate(self.ops):
                kind, h = op[0], der[op[1]]
                if kind == "affine":
                    der.append(np.asarray((op[2] @ h.T).T) + op[3])
                elif kind == "add":
                    der.append(h + der[op[2]])
                elif i not in keep:         # nothing depends on it
                    der.append(np.zeros((n, self.size[i + 1])))
                elif kind == "leaky":
                    A, _, z = keep[i]
                    a, l, u = op[2], low[op[1]], up[op[1]]
                    gd = h - z
                    line, free = self.lines(A, a, l, u, par["a", i])
                    grad["a", i] = np.where(free, A * (1 - a) * gd, 0.0)
                    grad["b", i] = -sign[i] * gd
                    der.append(np.where(z >= 0, z, a * z) + line * gd)
                elif kind == "max":
                    j, exact, w, A, line, z, top_z = keep[i]
                    gd = h[:, op[2]] - z
                    grad["f", i] = np.where(exact, 0.0, A * (line * gd).sum(-1))
                    der.append(np.where(exact, np.take_along_axis(h, j, -1),
                                        (w * gd).sum(-1) + top_z))
                elif i in self.curves:
                    A, f, m, k, end = keep[i]
                    line = m * h + k
                    grad["f", i] = A * (line - end)
                    der.append(f * line + (1 - f) * end)
                elif i in self.softs:
                    A, f, (p, a, q, b), end = keep[i]
                    r = h.reshape(A.shape[:-1] + (-1, op[2]))
                    line = np.where(A >= 0, *(
                        (np.einsum("...rij,...rj->...ri", w, r) + k).reshape(A.shape)
                        for w, k in ((p, a), (q, b))))
                    grad["f", i] = A * (line - end)
                    der.append(f * line + (1 - f) * end)
                elif kind == "mul":
                    A, _, _, x_, y_ = keep[i]
                    box = low[op[1]], up[op[1]], low[op[2]], up[op[2]]
                    one, two = (self.bent_by(np.where(A >= 0, 1.0, -1.0), t, *box)
                                for t in (par["m", i], par["m", i] + 1))
                    s, gx, gy = np.where(A >= 0, 1.0, -1.0), h - x_, der[op[2]] - y_
                    grad["m", i] = np.abs(A) * ((two[0] - one[0]) * gx + (two[1] - one[1]) * gy)
                    der.append(x_ * y_ + s * (one[0] * gx + one[1] * gy))
                elif kind == "square":
                    A, _, x_ = keep[i]
                    l, u = low[op[1]], up[op[1]]
                    s = np.where(A >= 0, 1.0, -1.0)
                    grad["m", i] = np.where(A >= 0, 2 * A * (u - l) * (h - x_), 0.0)
                    der.append(x_ * x_ + s * self.bent_by(s, par["m", i], l, u) * (h - x_))
                else:
                    der.append(keep[i])
                if ("sign", i) in keep:
                    der[-1] = der[-1] - keep["sign", i] * self.err[i]
            if mix:
                grad["w", 0] = c0 + der[-1] @ C0.T + x @ E0.T
            for key, g in grad.items():
                m1[key] = 0.9 * m1[key] + 0.1 * g
                m2[key] = 0.999 * m2[key] + 0.001 * g * g
                step = m1[key] / (1 - 0.9 ** t) / (np.sqrt(m2[key] / (1 - 0.999 ** t)) + 1e-12)
                par[key] = np.maximum(par[key] + rate * size.get(key, 1.0) * step, 0)
                if key[0] in "afm":
                    par[key] = np.minimum(par[key], 1)
                if key[0] == "w":
                    par[key] = np.maximum(par[key], 1e-6)
                    par[key] = par[key] / par[key].sum(-1, keepdims=True)
            rate *= decay
        return best, slopes, coefs, weights

    def write(self, goal, low, up, slopes, w, digits, doubt=None):
        """The ``backward`` entry of a problem and the bound that the checker finds from it.
        ``slopes``: None for the checker's own. ``doubt``: the entries of the ReLUs, by operation,
        whose slopes are written in any case, since the checker's own may be others; so are those
        of ties."""
        C, E, c = goal
        entry: dict = {}
        if w is not None:
            w = np.array([float(f"{v:.{digits}g}") for v in w])
            C, E, c = w @ C, w @ E, w @ c
            entry["weights"] = w.tolist()
        given = []

        def slope(i, A, a, l, u):
            d = self.auto(i, A, a, l, u)
            some = np.abs(slopes[i] - d[0]) > 1e-4 * (np.abs(A[0]) + 1e-9) if slopes else False
            open_ = np.abs(l + u) < TIE * (u - l)
            if doubt is not None:
                open_ = open_ | doubt[i]
            some = some | (open_ & (l < 0) & (u > 0)).reshape(-1)
            js = np.nonzero(np.broadcast_to(some, A[0].shape))[0]
            if len(js):
                vals = [float(f"{(slopes[i] if slopes else d[0])[j]:.{digits}g}") for j in js]
                d[0][js] = vals
                given.append({"op": i, "entries": js.tolist(), "values": vals})
            return d

        def factor(i, A):
            f = np.zeros(A.shape) if i in self.softs else np.ones(A.shape)
            used = A[0] < 0 if i in self.pools else A[0] != 0
            js = np.nonzero(used & (np.abs(slopes[i] - f[0]) > 1e-4))[0]
            if len(js):
                f[0][js] = [float(f"{slopes[i][j]:.{digits}g}") for j in js]
                given.append({"op": i, "entries": js.tolist(), "values": f[0][js].tolist()})
            return f

        def bend(i, A, *box):
            old = self.middle(i, A, *box)
            new = self.bent_by(A, slopes[i], *box)
            if len(box) == 2:
                old, new = (old,), (new,)
            entries = {}
            out = [np.broadcast_to(d, A.shape).copy() for d in old]
            for k, (d, w) in enumerate(zip(out, new)):
                for j in np.nonzero(np.abs(w[0] - d[0]) > 1e-4 * (np.abs(A[0]) + 1e-9))[0]:
                    d[0, j] = entries[len(old) * int(j) + k] = float(f"{w[0, j]:.{digits}g}")
            if entries:
                js = sorted(entries)
                given.append({"op": i, "entries": js, "values": [entries[j] for j in js]})
            return out[0] if len(box) == 2 else tuple(out)

        val = self.back(self.top, C[None], E[None], c, low, up, slope, None, factor, bend)[0]
        if given:
            entry["slopes"] = given[::-1]
        return entry, float(val[0])

    def run(self, x):
        """The vectors of all the nodes at a batch of inputs."""
        vals = [x]
        for op in self.ops:
            h = vals[op[1]]
            if op[0] == "affine":
                vals.append(np.asarray((op[2] @ h.T).T) + op[3])
            elif op[0] == "leaky":
                vals.append(np.where(h >= 0, h, op[2] * h))
            elif op[0] == "add":
                vals.append(h + vals[op[2]])
            elif op[0] == "mul":
                vals.append(h * vals[op[2]])
            elif op[0] == "square":
                vals.append(h * h)
            elif op[0] == "max":
                vals.append(h[:, op[2]].max(-1))
            else:
                vals.append(_smooth(op[0], h, *op[2:]))
        return vals

    def attack(self, C, E, c, mix):
        """Inputs where a claim looks broken (``Backward.attack`` on a graph)."""
        rng = np.random.default_rng(0)
        x = self.lo + (self.hi - self.lo) * rng.random((STARTS * len(c), len(self.lo)))
        row = np.arange(len(x)) % len(c)
        for t in range(MOVES):
            vals = self.run(x)
            all_ = c + vals[-1] @ C.T + x @ E.T
            if mix:
                row = all_.argmax(-1)
            val = all_[np.arange(len(x)), row]
            if (val < 0).any() or t == MOVES - 1:
                best = np.argsort(val)[:4]
                return x[best[val[best] < 1e-6 * (1 + np.abs(c).max())]]
            g = {self.top: C[row]}
            for i in range(self.top - 1, -1, -1):
                if i + 1 not in g:
                    continue
                G, op = g.pop(i + 1), self.ops[i]
                h, y = vals[op[1]], vals[i + 1]
                if op[0] == "affine":
                    G = _times(G, op[2])
                elif op[0] == "leaky":
                    G = G * np.where(h > 0, 1.0, op[2])
                elif op[0] == "add":
                    g[op[2]] = g.get(op[2], 0) + G
                elif op[0] == "max":
                    at = np.take_along_axis(np.broadcast_to(op[2], (len(x),) + op[2].shape),
                                            h[:, op[2]].argmax(-1)[..., None], -1)[..., 0]
                    B = np.zeros_like(h)
                    np.add.at(B, (np.arange(len(x))[:, None], at), G)
                    G = B
                elif op[0] == "softmax":
                    r, w = (v.reshape(len(x), -1, op[2]) for v in (G, y))
                    G = (w * (r - (r * w).sum(-1, keepdims=True))).reshape(y.shape)
                elif op[0] == "mul":
                    g[op[2]] = g.get(op[2], 0) + G * h
                    G = G * vals[op[2]]
                elif op[0] in ("square", "exp", "recip", "sin", "cos"):
                    G = G * {"square": lambda: 2 * h, "exp": lambda: y, "recip": lambda: -y * y,
                             "sin": lambda: np.cos(h), "cos": lambda: -np.sin(h)}[op[0]]()
                else:
                    G = G * (y * (1 - y) if op[0] == "sigmoid" else 1 - y * y)
                g[op[1]] = g.get(op[1], 0) + G
            step = np.sign(g.get(0, 0) + E[row]) * (self.hi - self.lo) * 0.25 * 0.88 ** t
            x = np.clip(x - step, self.lo, self.hi)
        return x[:0]


def _corners(S, C, E, c):
    """Corners of the input box where every claim looks broken: a walk that changes one input at a
    time, the one after which the claims lack the least in all, and not one changed lately
    (*tabu search*). The solutions of a query on choices, such as a formula of propositional logic
    written as a network, are often corners, and out of reach for steps along the gradient."""
    free = np.nonzero(S.hi > S.lo)[0]
    n, weights = len(free), sum(_count(op[2]) for op in S.ops if op[0] == "affine")
    steps = min(WALK, int(WALK_WORK / (WALKS * n * weights + 1)))
    if n <= FEW_INPUTS or steps < WALK_LEAST:
        return

    def lacks(x):
        return np.maximum(c + S.run(x)[-1] @ C.T + x @ E.T, 0).sum(-1)

    rng = np.random.default_rng(0)
    # from the middle, each input to the end that is better there; then random corners
    mid = (S.lo + S.hi) / 2
    tries = np.repeat(mid[None], 2 * n, 0)
    tries[np.arange(n), free], tries[n + np.arange(n), free] = S.lo[free], S.hi[free]
    val = lacks(tries).reshape(2, n)
    up = rng.random((WALKS, n)) < 0.5
    up[0] = val[1] < val[0]
    until = np.zeros((WALKS, n), int)
    rows, best = np.arange(WALKS), np.full(WALKS, np.inf)
    base = np.repeat(mid[None], WALKS, 0)
    small = 1e-9 * (1 + np.abs(c).max())
    for t in range(steps):
        base[:, free] = np.where(up, S.hi[free], S.lo[free])
        x = np.repeat(base[:, None], n, 1)
        x[:, np.arange(n), free] = np.where(up, S.lo[free], S.hi[free])
        val = lacks(x.reshape(WALKS * n, -1)).reshape(WALKS, n)
        if val.min() <= small:
            w, j = np.unravel_index(val.argmin(), val.shape)
            yield x[w, j]
            return
        # a change made lately only if it is the best of all so far
        held = (until > t) & (val >= best[:, None])
        j = np.where(held, np.inf, val + 1e-9 * rng.random(val.shape)).argmin(1)
        best = np.minimum(best, val[rows, j])
        up[rows, j] ^= True
        until[rows, j] = t + 1 + rng.integers(TABU, 2 * TABU, WALKS)


def _by_input(ops, S, goals, goal, mix, max_leaves):
    """A proof that halves the input box, and finds the ranges again in each part: for networks with
    few inputs, whose smooth functions and products get nearly linear there. The steps of the proof,
    or None."""
    C, E, c0 = goals
    m = 1 if mix else len(c0)
    extra = {}
    if S.boxes is not None:
        for i, op in enumerate(S.ops):
            if op[0] in _SMOOTH and i not in S.softs:
                l, u = S.box(op, *([box[side] for box in S.boxes] for side in (0, 1)))
                extra[i] = np.maximum(l - S.boxes[i + 1][0], S.boxes[i + 1][1] - u).max() + 1e-12
    out, todo, leaves = [], [(S.lo, S.hi)], 0
    while todo:
        lo, hi = todo.pop()
        T = S.on(lo, hi)
        T.extra = extra
        low, up = T.ranges()
        low[0] = np.broadcast_to(low[0], (m, len(lo)))
        sign = {i: np.zeros((m, T.size[T.ops[i][1]])) for i in T.bent}
        val, ds, _, w = T.ascend(goals, low, up, sign, goal, mix)
        entries = []
        for p in range(m):
            one = (C, E, c0) if mix else (C[p], E[p], c0[p])
            entry, v = T.write(one, [lo] + low[1:], up, {i: d[p] for i, d in ds.items()},
                               w[p] if mix else None, 6)
            if v <= goal / 2:
                break
            entries.append(entry)
        if len(entries) == m:
            out += T.prefix() + [{"backward": entries}]
            leaves += 1
            continue
        if leaves + len(todo) + 2 > max_leaves:
            return None
        weight = (np.abs(np.broadcast_to(T.last, (len(T.last), len(lo)))).max(0) + 1e-9) * (hi - lo)
        j = int(weight.argmax())
        v = float(f"{(lo[j] + hi[j]) / 2:.12g}")
        if not lo[j] < v < hi[j]:
            return None
        out.append({"split": [0, j], "value": v})
        for side in (1, 0):
            a, b = lo.copy(), hi.copy()
            (a if side else b)[j] = v
            todo.append((a, b))
    return out


def _only_rounding(ops, x, run, goals, mix):
    """Whether the rounding errors alone leave no room for a claim at the input ``x``: no proof
    exists then, whatever the splits."""
    S = Graph(ops, x, x, run)
    low, up = S.ranges()
    n = 1 if mix else len(goals[2])
    low[0] = np.broadcast_to(low[0], (n, len(x)))
    sign = {i: np.zeros((n, S.size[S.ops[i][1]])) for i in S.bent}
    return bool((S.ascend(goals, low, up, sign, 0.0, mix)[0] <= 0).any())


def _pool_cut(S, low, up, As, p):
    """The maximum whose bound costs the most in problem ``p``, as a cut ``(node, entry, value)``
    that settles one rival of its greatest lower end: below the value it cannot win, above it
    raises that end. With what it costs."""
    cut, gain = None, 0.0
    for i in S.pools:
        if i not in As:
            continue
        s, g = S.ops[i][1], S.ops[i][2]
        l, u = (v[s][p] if v[s].ndim == 2 else v[s] for v in (low, up))
        lg, ug = l[g], u[g]
        best = lg.max(-1)
        at = g[np.arange(len(g)), lg.argmax(-1)]
        rival = np.where(g == at[:, None], -np.inf, ug)
        weight = np.where(As[i][p] < 0, -As[i][p], WON * As[i][p])
        loss = weight * np.maximum(rival.max(-1) - best, 0)
        k = int(loss.argmax())
        if loss[k] > gain:
            j = int(g[k][rival[k].argmax()])
            v = best[k] - 1e-9 * (1 + abs(best[k]))
            if v <= l[j] + 1e-6 * (u[j] - l[j]):
                v = (l[j] + u[j]) / 2
            cut, gain = (s, j, float(f"{v:.12g}")), loss[k]
    return cut, gain


def _product_cut(S, low, up, As, p):
    """The product, square or softmax whose planes cost the most in problem ``p``, as a cut of one
    of its inputs in the middle: the one with the widest interval. With what it costs."""
    cut, gain = None, 1e-9
    for i in S.products + S.softs:
        if i not in As:
            continue
        op, A = S.ops[i], np.abs(As[i][p])
        of = [op[1], op[2]] if op[0] == "mul" else [op[1]]
        box = [[v[s][p] if v[s].ndim == 2 else v[s] for v in (low, up)] for s in of]
        wide = np.stack([u - l for l, u in box])
        if op[0] == "softmax":
            n = op[2]
            loss = np.repeat((A * (up[i + 1] - low[i + 1])).reshape(-1, n).sum(-1), n) \
                * wide[0] / (1 + wide[0])
        else:
            loss = A * wide.prod(0) / 4 * (wide[0] if len(of) == 1 else 1)
        j = int(loss.argmax())
        if loss[j] > gain:
            k = int(wide[:, j].argmax())
            v = float(f"{(box[k][0][j] + box[k][1][j]) / 2:.6g}")
            if box[k][0][j] < v < box[k][1][j]:
                cut, gain = (of[k], j, v), loss[j]
    return cut, gain


def _curve_cut(S, low, up, As, p):
    """The function of one variable whose lines cost the most in problem ``p``, as a cut of its
    input at 0 or in the middle. With what it costs."""
    cut, gain = None, 1e-9
    for i in S.curves:
        if i not in As:
            continue
        s = S.ops[i][1]
        l, u = (v[s][p] if v[s].ndim == 2 else v[s] for v in (low, up))
        a, b, c, d = _lines(S.ops[i][0], l, u)
        loss = np.abs(As[i][p]) * ((c - a) * (l + u) / 2 + d - b)
        j = int(loss.argmax())
        if loss[j] > gain:
            v = (l[j] + u[j]) / 2
            if min(-l[j], u[j]) > 0.2 * (u[j] - l[j]):
                v = 0.0
            cut, gain = (s, j, float(f"{v:.6g}")), loss[j]
    return cut, gain


def planted(S, tree, found):
    """The nodes of a tree of splits on neurons, given as hints, that remain to be proved, and the
    slopes given for them. The splits go in ``found``. Hints of another shape raise ``ValueError``.
    """
    todo, first, stack = [], {}, [((), {}, tree)]
    while stack:
        path, cuts, t = stack.pop()
        if "split" not in t:
            todo.append((path, cuts, []))
            first[path] = {}
            for layer, values in t.get("slopes", []):
                i = S.bent[layer] if 0 <= layer < len(S.bent) else None
                if i is None or len(values) != S.size[i + 1]:
                    raise ValueError(f"hints: no layer {layer} of {len(values)} ReLUs")
                first[path][i] = np.array([np.nan if v is None else float(v) for v in values])
            continue
        layer, j = t["split"]
        if layer == "input":
            raise ValueError("hints: a split of the input under a split of a neuron")
        if not (0 <= layer < len(S.bent) and 0 <= j < S.size[S.bent[layer] + 1]):
            raise ValueError(f"hints: no ReLU {j} in layer {layer}")
        s = S.ops[S.bent[layer]][1]
        found[path] = {"split": [s, j]}
        for side, v in (("below", -1.0), ("above", 1.0)):
            stack.append((path + (int(v > 0),), {**cuts, (s, j): v}, t[side]))
    return todo, first


def only_inputs(tree) -> bool:
    """Whether a tree given as hints has splits of inputs only, and no slopes."""
    stack = [tree]
    while stack:
        t = stack.pop()
        if "split" in t:
            if t["split"][0] != "input":
                return False
            stack += [t["below"], t["above"]]
        elif t.get("slopes"):
            return False
    return True


def follow(S, tree, prove) -> list:
    """The steps of a proof that follows the splits of the input in a tree given as hints;
    ``prove(S, tree)`` gives those of the rest, in each part of the box."""
    if tree.get("split", [None])[0] != "input":
        return prove(S, tree)
    j, v = tree["split"][1], float(tree["value"])
    if not (0 <= j < len(S.lo) and S.lo[j] < v < S.hi[j]):
        raise ValueError(f"hints: the split of input {j} at {v} is outside its interval")
    out = [{"split": [0, j], "value": v}]
    for side in ("below", "above"):
        lo, hi = S.lo.copy(), S.hi.copy()
        (hi if side == "below" else lo)[j] = v
        out += follow(S.on(lo, hi), tree[side], prove)
    return out


def search(ops, lo, hi, claims, any_of, max_leaves, test, run=None, graph=None, attack=True,
           hints=None):
    """The steps of a proof, or None when these bounds do not give one (a claim that holds by almost
    nothing, or a smooth activation whose box is too wide). The arguments are those of
    ``_backward.search``, with the operations of ``_expand`` for the network; ``run``, that of
    ``Graph``, for claims on the network as run in floating point; ``graph``, the ``Graph`` of the
    same operations on this box, if there is one already. ``attack``: whether to look for a
    counterexample first. ``hints``: a tree to start from (``planted``)."""
    S, mix = graph or Graph(ops, lo, hi, run), bool(any_of)
    rows = [(a, c, d) for a, c, d, _ in any_of] if mix else [([], c, d) for c, d in claims]
    n_out = S.size[-1]
    C = np.array([[-float(v) for v in c] or [0.0] * n_out for _, c, _ in rows])
    E = np.array([[-float(v) for v in a] or [0.0] * len(S.lo) for a, _, _ in rows])
    c0 = np.array([float(d) for _, _, d in rows])
    for x in S.attack(C, E, c0, mix) if attack else ():
        test(x)
    low0, up0 = S.ranges()
    if run is not None:                     # the centre, and the worst corner of the hardest claim
        val, xs = S.back(S.top, C, E, c0, low0, up0, S.auto)
        for x in ((S.lo + S.hi) / 2, xs[val.argmin()]):
            if _only_rounding(ops, x, (run[0], None, run[2]), (C, E, c0), mix):
                raise ValueError("the bounds on the rounding errors alone are larger than the margin "
                                 f"of a claim, at the input {x.tolist()}: use a more precise format "
                                 "for the sums, or a weaker claim")
    top = np.maximum(np.abs(low0[-1]), np.abs(up0[-1]))
    goal = MARGIN * float((1 + np.abs(c0) + np.abs(C) @ top).max())
    bent = S.curves or S.products or S.softs
    if bent and len(S.lo) <= FEW_INPUTS:
        steps = _by_input(ops, S, (C, E, c0), goal, mix, max_leaves)
        if steps is not None:
            return steps
    m = 1 if mix else len(rows)
    found: dict = {}
    # the nodes of the tree to treat: their paths, their signs, their other cuts
    todo, first = planted(S, hints, found) if hints else ([((), {}, [])], {})
    pooled = {S.ops[i][1] for i in S.mixed + S.products} | {
        S.ops[i][2] for i in S.products if S.ops[i][0] == "mul"}
    leaves = 0
    relaxed, tried, won, own, corners = Relaxed.of(S), 0, 0, 0, attack and mix
    while todo:
        if found and corners:                   # the whole box is not proved at once
            corners = False
            for x in _corners(S, C, E, c0):
                test(x)
        nodes, todo = todo[-BATCH:], todo[:-BATCH]
        low, up, sign = list(low0), list(up0), {}
        fixed = np.ones(len(nodes) * m, bool)
        by_node: dict = {}
        for i in S.bent:                        # two operations may read the same node
            by_node.setdefault(S.ops[i][1], []).append(i)
        for s, readers in by_node.items():
            marks = np.zeros((len(nodes), S.size[s]))
            for n, (_, cuts, _) in enumerate(nodes):
                for (node, j), v in cuts.items():
                    if node == s:
                        marks[n, j] = v
            marks = np.repeat(marks, m, 0)
            low[s] = np.where(marks > 0, np.maximum(low0[s], 0), low0[s])
            up[s] = np.where(marks < 0, np.minimum(up0[s], 0), up0[s])
            fixed &= ((low[s] >= 0) | (up[s] <= 0)).all(-1)
            for i in readers:
                sign[i] = marks
        for s in pooled:
            low[s] = np.broadcast_to(low[s], (len(fixed), S.size[s])).copy()
            up[s] = np.broadcast_to(up[s], (len(fixed), S.size[s])).copy()
            for n, (_, _, others) in enumerate(nodes):
                for node, j, side, v in others:
                    if node == s:
                        rows_ = slice(n * m, (n + 1) * m)
                        if side:
                            low[s][rows_, j] = np.maximum(low[s][rows_, j], v)
                        else:
                            up[s][rows_, j] = np.minimum(up[s][rows_, j], v)
        if not any(v.ndim == 2 for v in low):       # no node to split: a batch of one
            low[0] = np.broadcast_to(low[0], (len(fixed), S.size[0]))
        goals = (C, E, c0) if mix else tuple(np.concatenate([v] * len(nodes)) for v in (C, E, c0))
        given = {i: np.repeat([first.get(path, {}).get(i, np.full(S.size[i + 1], np.nan))
                               for path, _, _ in nodes], m, 0) for i in S.bent} if first else None
        best, ds, As, w = S.ascend(goals, low, up, sign, goal, mix, first=given)
        hard = np.nonzero(fixed & (best <= goal))[0] if S.bent else []
        if len(hard):                           # no split is left there: better slopes only
            def part(vs):
                return [v[hard] if v.ndim == 2 and len(v) == len(fixed) else v for v in vs]

            some = goals if mix else tuple(v[hard] for v in goals)
            again = S.ascend(some, part(low), part(up), {i: v[hard] for i, v in sign.items()},
                             goal, mix, LONG_STEPS, LONG_DECAY)
            best[hard] = again[0]
            for i in ds:
                ds[i][hard] = again[1][i]
            if mix:
                w = w.copy()
                w[hard] = again[3]
        gaps: dict = {}
        if tried >= LP_TRIES and won < LP_WORTH * own:
            relaxed = None
        for p in np.nonzero(best <= goal)[0] if relaxed else ():
            one = (C, E, c0) if mix else (goals[0][p], goals[1][p], goals[2][p])
            box = ([v[p] if v.ndim == 2 else v for v in vs] for vs in (low, up))
            got = relaxed.solve(one, *box, {i: v[p] for i, v in sign.items()})
            if got is None:
                continue
            val, slopes, weights, x, gaps[p] = got
            tried, won = tried + 1, won + (val > goal)
            if val > best[p]:
                best[p] = val
                for i in ds:
                    ds[i][p] = slopes[i]
                if mix:
                    w = np.array(w)
                    w[p] = weights
            if val <= goal and (one[2] + one[0] @ S.run(x[None])[-1][0] + one[1] @ x <= goal).all():
                test(x)
        for n, (path, cuts, others) in enumerate(nodes):
            entries = []
            for p in range(n * m, (n + 1) * m):
                if best[p] <= goal:
                    break
                one = (C, E, c0) if mix else (C[p - n * m], E[p - n * m], c0[p - n * m])
                box = [[v[p] if v.ndim == 2 else v for v in vs] for vs in (low, up)]
                for digits in (6, 17):
                    entry, val = S.write(one, *box, {i: d[p] for i, d in ds.items()},
                                         w[p] if mix else None, digits)
                    if val > goal / 2:
                        break
                else:
                    break
                entries.append(entry)
            if len(entries) == m:
                found[path] = {"backward": entries}
                leaves += 1
                own += path not in first
                if leaves + len(todo) > max_leaves:
                    raise ValueError(f"more than {max_leaves} leaves needed")
                continue
            p = n * m + len(entries)            # the first problem that is not proved
            cut, gain = None, 0.0
            for s, readers in by_node.items():
                l, u = low[s][p], up[s][p]
                un = (l < 0) & (u > 0)
                loss = np.where(un, 1e-9 * np.minimum(-l, u), 0.0)
                for i in readers:
                    if i in As:
                        a, A = S.ops[i][2], As[i][p]
                        # the depth of the triangle, where the chord is used
                        chord = un & ((A >= 0) != (a <= 1))
                        loss = loss + np.where(chord, np.abs(A) * abs(1 - a) * -l * u
                                               / np.maximum(u - l, 1e-300), 0.0)
                if p in gaps:                   # where the relaxed problem's solution is wrong
                    loss = 1e-6 * loss + np.where(un, sum(np.abs(As[i][p]) * gaps[p][i]
                                                          for i in readers if i in As), 0.0)
                j = int(loss.argmax())
                if loss[j] > gain:
                    cut, gain = (s, j), loss[j]
            other, loss = max((_pool_cut(S, low, up, As, p), _curve_cut(S, low, up, As, p),
                               _product_cut(S, low, up, As, p)),
                              key=lambda r: r[1] if r[0] else -1.0)
            if other is not None and loss > gain:
                s, j, v = other
                found[path] = {"split": [s, j], "value": v}
                for side in (0, 1):
                    todo.append((path + (side,), cuts, others + [(s, j, side, v)]))
                continue
            if cut is None:
                return None
            found[path] = {"split": list(cut)}
            for side, v in ((0, -1.0), (1, 1.0)):
                todo.append((path + (side,), {**cuts, cut: v}, others))
    out, stack = S.prefix(), [()]
    while stack:
        path = stack.pop()
        out.append(found[path])
        if "split" in found[path]:
            stack += [path + (1,), path + (0,)]
    return out
