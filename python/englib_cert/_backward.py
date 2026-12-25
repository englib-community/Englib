"""Backward linear bounds of ReLU networks, in floating point (needs numpy): the search behind the
``ranges`` and ``backward`` nodes of ``relu-proof``.

To bound ``c · y`` from below, go back through the layers. At a ReLU, a term ``A max(0, z)`` with
``z`` in ``[l, u]`` is at least ``d z + k`` for **any** slope ``d``, with ``k`` the least of
``A max(0, z) − d z`` at ``z = l``, ``z = u`` and ``z = 0``. So any slopes give a true bound, and
the checker recomputes it exactly; here they are chosen to make it large, by a few steps of ascent.
For a neuron split on its sign, the interval ends at 0 and the slope is free on one side: that is
how a split helps.

Everything is done for a batch of problems at once. Nothing here is trusted.
"""

from __future__ import annotations

import numpy as np

#: The names this module exports: none, it serves relu_proof_certificate.
__all__ = []

#: Steps of ascent at a node of the tree, their first size and its decay.
STEPS, RATE, DECAY = 40, 0.25, 0.97
#: The same for a node where every neuron is fixed: no split is left, only better slopes.
LONG_STEPS, LONG_DECAY = 1500, 0.996
#: Nodes of the tree treated together.
BATCH = 64
#: A bound must exceed 0 by this, relative to the size of the claim, to be kept: more than the
#: rounding of the search.
MARGIN = 1e-7
#: Starts and steps of the search for a counterexample.
STARTS, MOVES = 32, 40


class Backward:
    """The network and the input box in floating point."""

    def __init__(self, net, lo, hi):
        self.W = [np.array([[float(v) for v in row] for row in W]) for W, _ in net]
        self.b = [np.array([float(v) for v in b]) for _, b in net]
        self.lo = np.array([float(v) for v in lo])
        self.hi = np.array([float(v) for v in hi])
        self.k = len(net) - 1
        self.hidden = [len(b) for b in self.b[:-1]]

    @staticmethod
    def auto(A, l, u):
        """``autoSlope`` of the checker."""
        s = u / np.maximum(u - l, 1e-300)
        return np.where(l >= 0, A, np.where(u <= 0, 0.0, np.where(
            A >= 0, np.where(-l < u, A, 0.0), A * s)))

    @staticmethod
    def const(A, d, l, u):
        """``reluConst`` of the checker, and the ``z`` that gives it."""
        zero = np.clip(0.0, l, u)
        l, u, zero, A, d = np.broadcast_arrays(l, u, zero, A, d)
        pts = np.stack([l, u, zero])
        vals = A * np.maximum(pts, 0) - d * pts
        pick = vals.argmin(0)[None]
        return np.take_along_axis(vals, pick, 0)[0], np.take_along_axis(pts, pick, 0)[0]

    def back(self, C, E, c, k, low, up, slope):
        """Lower bounds of ``c + C · z_k + E · x`` for each row, ``z_k`` the affine output of layer
        ``k``; ``slope(i, A, l, u)`` gives the slopes at layer ``i``. Returns the bounds, the
        slopes, the coefficients ``A`` and the inputs that give the bounds."""
        A, c = C @ self.W[k], c + C @ self.b[k]
        ds, As = [None] * k, [None] * k
        for i in range(k - 1, -1, -1):
            d = slope(i, A, low[i], up[i])
            c = c + self.const(A, d, low[i], up[i])[0].sum(-1) + d @ self.b[i]
            ds[i], As[i] = d, A
            A = d @ self.W[i]
        A = A + E
        x = np.where(A >= 0, self.lo, self.hi)
        return c + (A * x).sum(-1), ds, As, x

    def ranges(self):
        """The ranges of the hidden neurons as the checker finds them (``ranges``): intervals, then
        backward bounds for those of unknown sign, layer by layer."""
        low, up, x, y = [], [], self.lo, self.hi
        for W, b in list(zip(self.W, self.b))[:-1]:
            p, m = np.maximum(W, 0), np.minimum(W, 0)
            low.append(p @ x + m @ y + b)
            up.append(p @ y + m @ x + b)
            x, y = np.maximum(low[-1], 0), np.maximum(up[-1], 0)
        for k in range(1, self.k):
            js = np.nonzero((low[k] < 0) & (up[k] > 0))[0]
            if len(js):
                eye = np.eye(self.hidden[k])[js]
                v = self.back(np.concatenate([eye, -eye]), 0.0, 0.0, k, low, up,
                              lambda i, A, l, u: self.auto(A, l, u))[0]
                low[k][js] = np.maximum(low[k][js], v[:len(js)])
                up[k][js] = np.minimum(up[k][js], -v[len(js):])
        return low, up

    def ascend(self, goals, low, up, sign, goal, mix, steps=STEPS, decay=DECAY):
        """The best bounds found for a batch of nodes, with their slopes and weights. ``goals`` is
        ``(C, E, c)``: without ``mix`` one row per problem of the batch; with ``mix`` the claims of
        ``any_of``, of which each problem takes a weighted sum. ``sign`` marks the split neurons
        (1 on, −1 off)."""
        C0, E0, c0 = goals
        k, n = self.k, len(low[0])
        par = {("a", i): (up[i] > -low[i]).astype(float) for i in range(k)}
        par.update({("b", i): np.zeros_like(low[i]) for i in range(k)})
        if mix:
            par["w", 0] = np.full((n, len(c0)), 1.0 / len(c0))
        m1 = {key: np.zeros_like(v) for key, v in par.items()}
        m2 = {key: np.zeros_like(v) for key, v in par.items()}

        def slope(i, A, l, u):
            on, un = l >= 0, (l < 0) & (u > 0)
            line = np.where(A >= 0, np.where(un, par["a", i], on),
                            np.where(un, u / np.maximum(u - l, 1e-300), on))
            return A * line - sign[i] * par["b", i]

        best, keep, weights, size, rate = None, None, None, {}, RATE
        for t in range(1, steps + 1):
            w = par.get(("w", 0))
            C, E, c = (w @ C0, w @ E0, w @ c0) if mix else (C0, E0, c0)
            val, ds, As, x = self.back(C, E, c, k, low, up, slope)
            if best is None:
                best, keep, weights = val.copy(), [d.copy() for d in ds], w
                size = {("b", i): 0.4 * np.abs(A).max(-1, keepdims=True)
                        for i, A in enumerate(As)}
            else:
                win = val > best
                best = np.where(win, val, best)
                for q, d in zip(keep, ds):
                    q[win] = d[win]
                if mix:
                    weights = np.where(win[:, None], w, weights)
            if (best > goal).all() or t == steps:
                break
            grad = {}
            a = x                       # the derivative of the bound in A, from the inputs up
            for i in range(k):
                l, u = low[i], up[i]
                z = self.const(As[i], ds[i], l, u)[1]
                gd = a @ self.W[i].T + self.b[i] - z
                pos, on, un = As[i] >= 0, l >= 0, (l < 0) & (u > 0)
                line = np.where(pos, np.where(un, par["a", i], on),
                                np.where(un, u / np.maximum(u - l, 1e-300), on))
                grad["a", i] = np.where(un & pos, As[i] * gd, 0.0)
                grad["b", i] = -sign[i] * gd
                a = np.maximum(z, 0) + line * gd
            if mix:
                grad["w", 0] = c0 + (a @ self.W[k].T + self.b[k]) @ C0.T + x @ E0.T
            for key, g in grad.items():
                m1[key] = 0.9 * m1[key] + 0.1 * g
                m2[key] = 0.999 * m2[key] + 0.001 * g * g
                step = m1[key] / (1 - 0.9 ** t) / (np.sqrt(m2[key] / (1 - 0.999 ** t)) + 1e-12)
                par[key] = par[key] + rate * size.get(key, 1.0) * step
                par[key] = np.maximum(par[key], 0)
                if key[0] == "a":
                    par[key] = np.minimum(par[key], 1)
                if key[0] == "w":
                    par[key] = np.maximum(par[key], 1e-6)
                    par[key] = par[key] / par[key].sum(-1, keepdims=True)
            rate *= decay
        return best, keep, weights

    def write(self, goal, low, up, ds, w, digits):
        """The ``backward`` entry of a problem, with the slopes that differ from the checker's own,
        and the bound that the checker finds from it (in floating point)."""
        C, E, c = goal
        entry: dict = {}
        if w is not None:
            w = np.array([float(f"{v:.{digits}g}") for v in w])
            C, E, c = w @ C, w @ E, w @ c
            entry["weights"] = w.tolist()
        neurons, slopes = [[] for _ in ds], [[] for _ in ds]

        def slope(i, A, l, u):
            d = self.auto(A, l, u)
            for j in np.nonzero(np.abs(ds[i] - d) > 1e-4 * (np.abs(A) + 1e-9))[0]:
                d[j] = float(f"{ds[i][j]:.{digits}g}")
                neurons[i].append(int(j))
                slopes[i].append(float(d[j]))
            return d

        val = self.back(C, E, c, self.k, low, up, slope)[0]
        if any(neurons):
            entry.update(neurons=neurons, slopes=slopes)
        return entry, float(val)

    def run(self, x):
        """The outputs at a batch of inputs, and the layers' active neurons."""
        on = []
        for W, b in zip(self.W[:-1], self.b[:-1]):
            z = x @ W.T + b
            on.append(z > 0)
            x = np.maximum(z, 0)
        return x @ self.W[-1].T + self.b[-1], on

    def attack(self, C, E, c, mix):
        """Inputs where a claim looks broken, by descent on ``c + C · y + E · x`` (on the greatest
        of them with ``mix``: all the claims are then broken)."""
        rng = np.random.default_rng(0)
        x = self.lo + (self.hi - self.lo) * rng.random((STARTS * len(c), len(self.lo)))
        row = np.arange(len(x)) % len(c)
        for t in range(MOVES):
            y, on = self.run(x)
            vals = c + y @ C.T + x @ E.T
            if mix:
                row = vals.argmax(-1)
            val = vals[np.arange(len(x)), row]
            if (val < 0).any() or t == MOVES - 1:
                best = np.argsort(val)[:4]
                return x[best[val[best] < 1e-6 * (1 + np.abs(c).max())]]
            g = C[row]
            for W, s in zip(self.W[:0:-1], on[::-1]):
                g = (g @ W) * s
            g = g @ self.W[0] + E[row]
            x = np.clip(x - np.sign(g) * (self.hi - self.lo) * 0.25 * 0.88 ** t, self.lo, self.hi)
        return x[:0]


def search(net, lo, hi, claims, any_of, max_leaves, test, cache=None):
    """The nodes of a proof by backward bounds, or None when it does not succeed (a claim that holds
    by almost nothing). ``claims`` are pairs ``(c, d)``, all to hold; ``any_of``, if not empty,
    quadruples ``(a, c, d, strict)`` of which one must hold. ``test(x)`` is called with inputs that
    may break the claims, and raises if one does. ``cache`` keeps the network and its ranges for
    further calls on the same network. Raises ``ValueError`` beyond ``max_leaves`` leaves."""
    if len(net) < 2:
        return None
    box = (tuple(lo), tuple(hi))
    if cache is None or box not in cache:
        base = Backward(net, lo, hi)
        cache = {} if cache is None else cache
        cache[box] = base, *base.ranges()
    S, low0, up0 = cache[box]
    mix = bool(any_of)
    rows = [(a, c, d) for a, c, d, _ in any_of] if mix else [([], c, d) for c, d in claims]
    n_out = len(S.b[-1])
    C = np.array([[-float(v) for v in c] or [0.0] * n_out for _, c, _ in rows])
    E = np.array([[-float(v) for v in a] or [0.0] * len(S.lo) for a, _, _ in rows])
    c0 = np.array([float(d) for _, _, d in rows])
    for x in S.attack(C, E, c0, mix):
        test(x)
    top = np.maximum(np.abs(low0[-1]), np.abs(up0[-1]))
    goal = MARGIN * float((1 + np.abs(c0) + np.abs(C @ S.W[-1]) @ top + np.abs(C @ S.b[-1])).max())
    k, m = S.k, 1 if mix else len(rows)
    found: dict = {}
    todo = [((), [np.zeros(n) for n in S.hidden])]
    leaves = 0
    while todo:
        nodes, todo = todo[-BATCH:], todo[:-BATCH]
        sign = [np.repeat(np.stack([s[i] for _, s in nodes]), m, 0) for i in range(k)]
        low = [np.where(s > 0, np.maximum(l, 0), l) for s, l in zip(sign, low0)]
        up = [np.where(s < 0, np.minimum(u, 0), u) for s, u in zip(sign, up0)]
        goals = (C, E, c0) if mix else tuple(np.concatenate([v] * len(nodes)) for v in (C, E, c0))
        best, ds, w = S.ascend(goals, low, up, sign, goal, mix)
        # where no neuron of unknown sign is left, the slopes are all there is to improve
        fixed = np.all([((l >= 0) | (u <= 0)).all(-1) for l, u in zip(low, up)], 0)
        hard = np.nonzero(fixed & (best <= goal))[0]
        if len(hard):
            some = goals if mix else tuple(v[hard] for v in goals)
            again = S.ascend(some, *([v[hard] for v in t] for t in (low, up, sign)), goal, mix,
                             LONG_STEPS, LONG_DECAY)
            best[hard] = again[0]
            for d, new in zip(ds, again[1]):
                d[hard] = new
            if mix:
                w = w.copy()
                w[hard] = again[2]
        for n, (path, marks) in enumerate(nodes):
            entries = []
            for p in range(n * m, (n + 1) * m):
                at = [[t[i][p] for i in range(k)] for t in (low, up, ds)]
                one = (C, E, c0) if mix else (C[p - n * m], E[p - n * m], c0[p - n * m])
                if best[p] <= goal:
                    break
                for digits in (6, 17):
                    entry, val = S.write(one, *at, w[p] if mix else None, digits)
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
            p = n * m + len(entries)                    # the first problem that is not proved
            cut, gain = None, 0.0
            A = (w[p] @ C if mix else C[p - n * m]) @ S.W[k]
            for i in range(k - 1, -1, -1):
                l, u = low[i][p], up[i][p]
                un = (l < 0) & (u > 0)
                loss = np.where(un, np.minimum(A, 0) * l * u / np.maximum(u - l, 1e-300), 0.0)
                loss = loss + np.where(un, 1e-9 * np.minimum(-l, u), 0.0)
                j = int(loss.argmax())
                if loss[j] > gain:
                    cut, gain = (i, j), loss[j]
                A = ds[i][p] @ S.W[i]
            if cut is None:
                return None                             # every neuron is fixed: not by these bounds
            found[path] = {"split": list(cut)}
            for side, s in ((0, -1.0), (1, 1.0)):
                child = [v.copy() for v in marks]
                child[cut[0]][cut[1]] = s
                todo.append((path + (side,), child))
    out, stack = [{"ranges": True}] if k > 1 else [], [()]
    while stack:
        path = stack.pop()
        out.append(found[path])
        if "split" in found[path]:
            stack += [path + (1,), path + (0,)]
    return out
