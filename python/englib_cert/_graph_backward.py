"""Backward linear bounds of network graphs, in floating point (needs numpy; scipy keeps large
sparse layers small): the search behind ``net-graph-proof``.

The method is that of ``_backward`` on a graph of operations: a linear form in the output is carried
back to the input. An affine map gives its rows, a sum passes its coefficients to both terms, a
(leaky) ReLU is replaced by a line below it, a maximum by one of its entries or by its bound, a
sigmoid or a tanh by a line or by its box, and a softmax by its box. Nothing here is trusted: the checker computes every
bound again.
"""

from __future__ import annotations

import numpy as np

from ._backward import (BATCH, DECAY, LONG_DECAY, LONG_STEPS, MARGIN, MOVES, RATE, STARTS, STEPS)


#: The names this module exports: none, it serves net_graph_proof_certificate.
__all__ = []

#: The operations known by the box of their output.
_SMOOTH = ("sigmoid", "tanh", "softmax")

#: With sigmoids or tanh and at most this many inputs, a proof halves the input box.
FEW_INPUTS = 8

#: What a cut on a maximum is worth when its coefficient is above 0 (it is then replaced by one
#: of its entries), relative to one below 0: a choice that gave few leaves on the networks tried.
WON = 0.1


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


def _smooth(kind, x):
    if kind == "sigmoid":
        return 1 / (1 + np.exp(-x))
    if kind == "tanh":
        return np.tanh(x)
    e = np.exp(x - x.max(-1, keepdims=True))
    return e / e.sum(-1, keepdims=True)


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
    """``sigLines`` and ``tanhLines`` of the checker: slopes and constants, below and above."""
    k = 2 if kind == "tanh" else 1
    (a, b), (c, d) = _sig_below(k * l, k * u), _sig_below(-k * u, -k * l)
    d = 1 - d
    return (a, b, c, d) if k == 1 else (4 * a, 2 * b - 1, 4 * c, 2 * d - 1)


class Graph:
    """A network graph and its input box in floating point. ``ops`` are those of ``_expand``."""

    def __init__(self, ops, lo, hi, run=None):
        """``run``, for a network run in floating point: its precisions (``_precisions``) and the
        boxes of its nodes, rounding included (or None: computed here), then the declared
        accuracies of the library's sigmoid and tanh (None: known by the box only)."""
        self.prec = self.boxes = None
        lib = {"sigmoid": 0.0, "tanh": 0.0}
        if run is not None:
            lib = {k: None if v is None else float(v) for k, v in zip(lib, run[2])}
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
            elif kind == "add":
                self.ops.append((kind, s, op[2]))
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
        #: The sigmoids and tanh with lines, and the errors that move these lines apart.
        self.curves = {i: 0.0 for i, op in enumerate(self.ops) if lib.get(op[0]) is not None}
        if run is not None:
            u, eta = self.prec[1][:2]
            for i in self.curves:
                self.curves[i] = self._more(lib[self.ops[i][0]] * (u + eta), 1.0)
        #: The operations with a factor per output.
        self.mixed = self.pools + list(self.curves)
        self._memo: dict = {}
        #: What rounding adds to the boxes of the smooth operations, at the root.
        self.extra: dict = {}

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

    def curve(self, i, l, u):
        """The lines of the sigmoid or tanh ``i`` over the box of its input."""
        old = self._memo.get(i)
        if old is None or old[0] is not l or old[1] is not u:
            a, b, c, d = _lines(self.ops[i][0], l, u)
            e = self.curves[i] + 1e-11      # and what the checker rounds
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
        if kind == "softmax":
            el, eu = np.exp(np.clip(l, -700, 700)), np.exp(np.clip(u, -700, 700))
            return 1 / (1 + (eu.sum() - eu) / el), 1 / (1 + (el.sum() - el) / eu)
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

    def back(self, top, C, E, c, low, up, slope, keep=None, factor=None):
        """Lower bounds of ``c + C · (node top) + E · (input)`` for each row, and the inputs that
        give them. ``slope(i, A, a, l, u)`` gives the slopes at operation ``i``; ``keep`` receives,
        for each operation that is not affine, what the ascent needs; ``factor(i, A)`` gives the
        factors of the lines above the maxima and around the curves (1 by default)."""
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
        if self.boxes is not None:
            low, up = ([box[side] for box in self.boxes] for side in (0, 1))
        else:
            low, up = [self.lo], [self.hi]
            for op in self.ops:
                l, u = self.box(op, low, up)
                e = self.error(op, low, up)
                if e is None:
                    e = self.extra.get(len(low) - 1)
                if e is not None:
                    l, u = l - e, u + e
                low.append(l)
                up.append(u)
        self.err = [self.error(op, low, up) for op in self.ops]
        for i, op in enumerate(self.ops):
            if self.boxes is not None and op[0] in _SMOOTH:
                continue                    # its first box, a little wider than the checker's
            l, u = self.box(op, low, up)
            self.err[i] = e = self.error(op, low, up)
            if e is None:
                e = self.extra.get(i)
            if e is not None:
                l, u = l - e, u + e
            low[i + 1], up[i + 1] = np.maximum(low[i + 1], l), np.minimum(up[i + 1], u)
            if op[0] not in ("affine", "add") or (op[0] == "affine" and op[1] == 0):
                continue                    # an affine map of the input: its interval is exact
            readers = {o[0] for o in self.ops if o[1] == i + 1 and o[0] not in ("affine", "add")}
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
                                  self.auto)[0]
                    low[i + 1][part] = np.maximum(low[i + 1][part], v[:len(part)])
                    up[i + 1][part] = np.minimum(up[i + 1][part], -v[len(part):])
        return low, up

    def ascend(self, goals, low, up, sign, goal, mix, steps=STEPS, decay=DECAY):
        """The best bounds found for a batch of nodes of the tree, with their slopes, coefficients
        and weights (``Backward.ascend`` on a graph)."""
        C0, E0, c0 = goals
        n = next((len(v) for v in low if v.ndim == 2), len(C0))
        par = {}
        for i in self.bent:
            s = self.ops[i][1]
            shape = (n, self.size[s])
            par["a", i] = np.broadcast_to((up[s] > -low[s]).astype(float), shape).copy()
            par["b", i] = np.zeros(shape)
        for i in self.mixed:
            par["f", i] = np.ones((n, self.size[i + 1]))
        if mix:
            par["w", 0] = np.full((n, len(c0)), 1.0 / len(c0))
        m1 = {key: np.zeros_like(v) for key, v in par.items()}
        m2 = {key: np.zeros_like(v) for key, v in par.items()}

        def slope(i, A, a, l, u):
            return A * self.lines(A, a, l, u, par["a", i])[0] - sign[i] * par["b", i]

        def at(i):                          # where the coefficients are in what is kept
            return 0 if i in self.curves else 3

        best, slopes, coefs, weights, size, rate = None, {}, {}, None, {}, RATE
        for t in range(1, steps + 1):
            w = par.get(("w", 0))
            C, E, c = (w @ C0, w @ E0, w @ c0) if mix else (C0, E0, c0)
            keep: dict = {}
            val, x = self.back(self.top, C, E, c, low, up, slope, keep,
                               lambda i, A: par["f", i])
            bent = {i: keep[i] for i in self.bent if i in keep}
            if best is None:
                best, weights = val.copy(), w
                coefs = {i: v[0].copy() for i, v in bent.items()}
                slopes = {i: v[1].copy() for i, v in bent.items()}
                for i in self.mixed:
                    if i in keep:
                        coefs[i], slopes[i] = keep[i][at(i)].copy(), par["f", i].copy()
                size = {("b", i): 0.4 * np.abs(v[0]).max(-1, keepdims=True)
                        for i, v in bent.items()}
            else:
                win = val > best
                best = np.where(win, val, best)
                for i, v in bent.items():
                    coefs[i][win], slopes[i][win] = v[0][win], v[1][win]
                for i in self.mixed:
                    if i in keep:
                        coefs[i][win], slopes[i][win] = keep[i][at(i)][win], par["f", i][win]
                if mix:
                    weights = np.where(win[:, None], w, weights)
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
                if key[0] in "af":
                    par[key] = np.minimum(par[key], 1)
                if key[0] == "w":
                    par[key] = np.maximum(par[key], 1e-6)
                    par[key] = par[key] / par[key].sum(-1, keepdims=True)
            rate *= decay
        return best, slopes, coefs, weights

    def write(self, goal, low, up, slopes, w, digits):
        """The ``backward`` entry of a problem and the bound that the checker finds from it."""
        C, E, c = goal
        entry: dict = {}
        if w is not None:
            w = np.array([float(f"{v:.{digits}g}") for v in w])
            C, E, c = w @ C, w @ E, w @ c
            entry["weights"] = w.tolist()
        given = []

        def slope(i, A, a, l, u):
            d = self.auto(i, A, a, l, u)
            js = np.nonzero(np.abs(slopes[i] - d[0]) > 1e-4 * (np.abs(A[0]) + 1e-9))[0]
            if len(js):
                vals = [float(f"{slopes[i][j]:.{digits}g}") for j in js]
                d[0][js] = vals
                given.append({"op": i, "entries": js.tolist(), "values": vals})
            return d

        def factor(i, A):
            f = np.ones(A.shape)
            used = A[0] != 0 if i in self.curves else A[0] < 0
            js = np.nonzero(used & (np.abs(slopes[i] - 1) > 1e-4))[0]
            if len(js):
                f[0][js] = [float(f"{slopes[i][j]:.{digits}g}") for j in js]
                given.append({"op": i, "entries": js.tolist(), "values": f[0][js].tolist()})
            return f

        val = self.back(self.top, C[None], E[None], c, low, up, slope, None, factor)[0]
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
            elif op[0] == "max":
                vals.append(h[:, op[2]].max(-1))
            else:
                vals.append(_smooth(op[0], h))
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
                    G = y * (G - (G * y).sum(-1, keepdims=True))
                else:
                    G = G * (y * (1 - y) if op[0] == "sigmoid" else 1 - y * y)
                g[op[1]] = g.get(op[1], 0) + G
            step = np.sign(g.get(0, 0) + E[row]) * (self.hi - self.lo) * 0.25 * 0.88 ** t
            x = np.clip(x - step, self.lo, self.hi)
        return x[:0]


def _by_input(ops, S, goals, goal, mix, max_leaves):
    """A proof that halves the input box, and finds the ranges again in each part: for networks with few
    inputs, whose sigmoids and tanh get nearly linear there. The steps of the proof, or None."""
    C, E, c0 = goals
    m = 1 if mix else len(c0)
    run, extra = None, {}
    if S.boxes is not None:
        run = (S.prec, None, [S.lib[k] for k in ("sigmoid", "tanh")])
        for i, op in enumerate(S.ops):
            if op[0] in _SMOOTH:
                l, u = S.box(op, *([box[side] for box in S.boxes] for side in (0, 1)))
                extra[i] = np.maximum(l - S.boxes[i + 1][0], S.boxes[i + 1][1] - u).max() + 1e-12
    out, todo, leaves = [], [(S.lo, S.hi)], 0
    while todo:
        lo, hi = todo.pop()
        T = Graph(ops, lo, hi, run)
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
            out += [{"ranges": True}, {"backward": entries}]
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


def _curve_cut(S, low, up, As, p):
    """The sigmoid or tanh whose lines cost the most in problem ``p``, as a cut of its input at 0 or
    in the middle. With what it costs."""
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


def search(ops, lo, hi, claims, any_of, max_leaves, test, run=None):
    """The steps of a proof, or None when these bounds do not give one (a claim that holds by almost
    nothing, or a smooth activation whose box is too wide). The arguments are those of
    ``_backward.search``, with the operations of ``_expand`` for the network; ``run``, that of
    ``Graph``, for claims on the network as run in floating point."""
    S, mix = Graph(ops, lo, hi, run), bool(any_of)
    rows = [(a, c, d) for a, c, d, _ in any_of] if mix else [([], c, d) for c, d in claims]
    n_out = S.size[-1]
    C = np.array([[-float(v) for v in c] or [0.0] * n_out for _, c, _ in rows])
    E = np.array([[-float(v) for v in a] or [0.0] * len(S.lo) for a, _, _ in rows])
    c0 = np.array([float(d) for _, _, d in rows])
    for x in S.attack(C, E, c0, mix):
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
    if S.curves and len(S.lo) <= FEW_INPUTS:
        steps = _by_input(ops, S, (C, E, c0), goal, mix, max_leaves)
        if steps is not None:
            return steps
    m = 1 if mix else len(rows)
    found: dict = {}
    todo: list = [((), {}, [])]     # a node of the tree: its path, its signs, its other cuts
    pooled = {S.ops[i][1] for i in S.mixed}
    leaves = 0
    while todo:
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
        best, ds, As, w = S.ascend(goals, low, up, sign, goal, mix)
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
                j = int(loss.argmax())
                if loss[j] > gain:
                    cut, gain = (s, j), loss[j]
            other, loss = max((_pool_cut(S, low, up, As, p), _curve_cut(S, low, up, As, p)),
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
    out, stack = [{"ranges": True}], [()]
    while stack:
        path = stack.pop()
        out.append(found[path])
        if "split" in found[path]:
            stack += [path + (1,), path + (0,)]
    return out
