"""Producer of ``neural-loop`` certificates: a plant steered by a neural network stays in a chain of
regions at every step, or at every instant when the plant is a differential equation, whatever the
disturbance and the errors within their bounds.

A step of the loop is a network graph (``ops`` in ``Englib.Control.NeuralLoop``, ``Plant`` and
``Flow``), so the search is that of ``net-graph-proof``. Nothing here is trusted: the checker builds
the graph and its claims again.
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence

from .neural_net import _exact, _expand, _lit
from .neural_net_graph_proof import GraphCounterexample

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["neural_loop_certificate", "neural_loop_regions"]

#: Regions found by ``neural_loop_regions`` leave this part of their width around the states
#: sampled.
_ROOM = Fraction(1, 50)
#: The same for the regions of a plant given by its operations: they are found from bounds, not from
#: samples, so that a little room for the rounding of their ends is enough.
_SLACK = 0.004
#: The parts into which ``neural_loop_regions`` cuts a region to bound what comes after it.
_PARTS = 32
#: The box of the change during a period leaves this part of its width around the bounds found.
_DRIFT_ROOM = 0.1
#: After ``_STILL`` cuts that change the bounds by less than this part, no more are made.
_STILL, _SAME = 8, 0.002
_TOO_WIDE = ("no bound of the change of the state during a period: the period or the region is too "
             "large")
#: How many regions share the same cuts, before new ones are looked for.
_SHARED = 8


def _matrix(M):
    return [[_exact(a) for a in row] for row in M]


def _mul(M, N):
    return [[sum((a * N[k][j] for k, a in enumerate(row)), Fraction(0)) for j in range(len(N[0]))]
            for row in M]


def _inverse(T):
    """The inverse of a matrix of fractions."""
    n = len(T)
    M = [list(row) + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(T)]
    for i in range(n):
        p = next((k for k in range(i, n) if M[k][i] != 0), None)
        if p is None:
            raise ValueError("basis: the matrix has no inverse")
        M[i], M[p] = M[p], M[i]
        M[i] = [a / M[i][i] for a in M[i]]
        for k in range(n):
            if k != i and M[k][i] != 0:
                M[k] = [a - M[k][i] * b for a, b in zip(M[k], M[i])]
    return [row[n:] for row in M]


class _Loop:
    """The loop, with its step as a graph from ``(z, w, v, e)`` to the next ``z``."""

    def __init__(self, A, B, nodes, disturbance, command_error, measurement_error, basis, offset):
        self.A, self.B = _matrix(A), _matrix(B)
        n, m = len(self.A), len(self.B[0])
        self.n, self.m, self.nodes = n, m, nodes

        def bounds(what, v, k):
            v = [Fraction(0)] * k if v is None else [_exact(a) for a in v]
            if len(v) != k or min(v) < 0:
                raise ValueError(f"{what}: give {k} bounds, at least 0")
            return v

        self.W = bounds("disturbance", disturbance, n)
        self.V = bounds("command_error", command_error, m)
        self.E = bounds("measurement_error", measurement_error, n)
        self.c = [Fraction(0)] * n if offset is None else [_exact(a) for a in offset]
        one = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
        self.T = one if basis is None else _matrix(basis)
        self.Ti = _inverse(self.T)
        net, zero = _expand(nodes, n), [Fraction(0)] * n
        P, Q = _mul(self.Ti, _mul(self.A, self.T)), _mul(self.Ti, self.B)

        def row(*parts):
            return [(o + j, a) for o, r in parts for j, a in enumerate(r) if a != 0]

        def shift(op):
            if op[0] == "add":
                return ("add", op[1] + 1, op[2] + 1)
            return (op[0], op[1] + 1) + tuple(op[2:])

        k, z = len(net), 2 * n + m
        self.ops = [("affine", 0, [row((0, self.T[i]), (z, one[i])) for i in range(n)], zero)]
        self.ops += [shift(op) for op in net]
        self.ops += [
            ("affine", 0, [row((0, P[i]), (n, self.Ti[i]), (2 * n, Q[i])) for i in range(n)],
             [sum((a * b for a, b in zip(self.Ti[i], self.c)), Fraction(0)) for i in range(n)]),
            ("affine", k + 1, [row((0, Q[i])) for i in range(n)], zero),
            ("add", k + 2, k + 3)]

    def pack(self, region):
        """A region as in the certificate."""
        return {"low": _lit(region[0]), "high": _lit(region[1])}

    def box(self, region):
        lo, hi = region
        errors = self.W + self.V + self.E
        return list(lo) + [-a for a in errors], list(hi) + errors

    def prove(self, region, target, max_leaves):
        """The proof that ``region`` goes into ``target``."""
        from ._graph_backward import Graph, search
        n = self.n
        claims = []
        for i in range(n):
            unit = [Fraction(int(i == j)) for j in range(n)]
            claims += [(unit, target[1][i]), ([-a for a in unit], -target[0][i])]
        lo, hi = self.box(region)
        S = Graph(self.ops, lo, hi)

        def test(point):
            out = S.run(point[None])[-1][0]
            for i in range(n):
                if not float(target[0][i]) - 1e-9 <= out[i] <= float(target[1][i]) + 1e-9:
                    x = [sum((a * Fraction(float(b)) for a, b in zip(row, point)), Fraction(0))
                         for row in self.T]
                    raise GraphCounterexample(
                        x, f"the state {[round(float(a), 6) for a in x]} may leave: coordinate {i} "
                           f"of the region becomes {out[i]:.6g}, outside "
                           f"[{float(target[0][i]):.6g}, {float(target[1][i]):.6g}]")

        proof = search(self.ops, lo, hi, claims, [], max_leaves, test)
        if proof is None:
            raise ValueError("no proof found for a step: the region may be kept by almost nothing")
        return proof


def _rename(op, f):
    """An operation that reads node ``f(i)`` in place of node ``i``."""
    if op[0] in ("add", "mul"):
        return (op[0], f(op[1]), f(op[2]))
    return (op[0], f(op[1])) + tuple(op[2:])


def _place(ops, s, base):
    """``NeuralNet.place``: a graph inside a larger one, with its input at node ``s`` and its
    operations from node ``base`` on."""
    return [_rename(op, lambda i: s if i == 0 else base + i - 1) for op in ops]


def _sizes(ops, n):
    """The number of entries of each node."""
    sizes = [n]
    for op in ops:
        sizes.append(len(op[2]) if op[0] in ("affine", "max") else sizes[op[1]])
    return sizes


def _slopes(ops, sizes, v, first, k):
    """``Tangent.go``: the operations that give how fast the output of a graph changes, its nodes
    being those from ``v`` on, the slopes of its input at node ``first`` and the next node ``k``.
    Also the node of the last slope and the next node."""
    pos, out = [first], []
    for i, op in enumerate(ops):
        kind, s = op[0], op[1]
        if kind == "affine":
            new = [("affine", pos[s], op[2], [Fraction(0)] * len(op[3]))]
        elif kind == "add":
            new = [("add", pos[s], pos[op[2]])]
        elif kind == "mul":
            new = [("mul", pos[s], v + op[2]), ("mul", v + s, pos[op[2]]), ("add", k, k + 1)]
        elif kind == "square":
            new = [("mul", v + s, pos[s]), ("add", k, k)]
        elif kind == "exp":
            new = [("mul", v + i + 1, pos[s])]
        elif kind == "sin":
            new = [("cos", v + s), ("mul", k, pos[s])]
        elif kind in ("cos", "recip"):
            new = [("sin", v + s) if kind == "cos" else ("square", v + i + 1), ("mul", k, pos[s]),
                   ("affine", k + 1, [[(j, Fraction(-1))] for j in range(sizes[s])],
                    [Fraction(0)] * sizes[s])]
        else:
            raise ValueError(f"plant: with a period, no {kind} (it has no slope here)")
        out, k = out + new, k + len(new)
        pos.append(k - 1)
    return out, pos[-1], k


class _Part:
    """Bounds of the outputs of a graph on a part of the box of its inputs."""

    def __init__(self, S, lo, hi):
        import numpy as np
        self.lo, self.hi, n = lo, hi, S.size[-1]
        T = S.on(lo, hi)
        low, up = T.ranges()
        low[0] = np.broadcast_to(low[0], (2 * n, len(lo)))
        C = np.stack([np.eye(n), -np.eye(n)], 1).reshape(2 * n, n)      # up and down in turn
        v, _ = T.back(T.top, -C, np.zeros((2 * n, len(lo))), np.zeros(2 * n), low, up, T.auto)
        #: For entry ``i`` of the output: its upper end at ``2 i``, minus its lower one at
        #: ``2 i + 1``.
        self.top = -v
        #: How much of each bound comes from the width of each input.
        self.part = np.abs(T.last) * (hi - lo)

    def cut(self, S, j, v):
        """The two parts on both sides of the value ``v`` of input ``j``."""
        a, b = self.lo.copy(), self.hi.copy()
        a[j] = b[j] = v
        return _Part(S, self.lo, b), _Part(S, a, self.hi)

    def halves(self, S, rows):
        """The two halves of the part along an input, the one that lowers most the worst of the
        bounds ``rows`` of the ends ``goal``, and the entry and the value of the cut."""
        best = None
        order = self.part[rows].max(0).argsort()[::-1]
        for j in [int(j) for j in order[:2] if self.hi[j] > self.lo[j]]:
            v = float(f"{(self.lo[j] + self.hi[j]) / 2:.9g}")
            if not self.lo[j] < v < self.hi[j]:
                continue
            two = self.cut(S, j, v)
            gain = sum((self.top[rows] - P.top[rows]).sum() for P in two)
            if best is None or gain > best[0]:
                best = gain, two, j, v
        return best and best[1:]


class _PlantLoop:
    """The loop of a plant given by its operations: ``Plant.ops``, or ``Flow.ops`` with a period."""

    def __init__(self, plant, period, nodes, n, disturbance, command_error, measurement_error,
                 basis):
        net = _expand(nodes, n)
        m = _sizes(net, n)[-1]
        f = _expand(plant, n + m)
        sizes = _sizes(f, n + m)
        if sizes[-1] != n:
            raise ValueError(f"plant: it gives {sizes[-1]} numbers for {n} states")
        self.n, self.m, self.nodes, self.plant = n, m, nodes, plant
        self.net, self.f = net, f
        #: Cuts of the boxes, relative to their sizes: the regions of a chain are alike.
        self.parts: dict = {}
        self.cuts: dict = {}
        h = self.h = None if period is None else _exact(period)
        if h is not None and h <= 0:
            raise ValueError("period: it must be above 0")
        zero = [[Fraction(0)] * n] * n
        base = _Loop(zero, [[Fraction(0)] * m] * n, nodes, disturbance, command_error,
                     measurement_error, basis, None)
        self.W, self.V, self.E, self.T, self.Ti = base.W, base.V, base.E, base.T, base.Ti
        #: How much the disturbance moves each coordinate at most, in a step or in a period.
        self.push = [sum((abs(a) * w for a, w in zip(row, self.W)), Fraction(0)) * (h or 1)
                     for row in self.Ti]

        def row(*parts):
            return [(o + j, a) for o, r in parts for j, a in enumerate(r) if a != 0]

        def linear(s, rows):
            return ("affine", s, rows, [Fraction(0)] * len(rows))

        one, none = Fraction(1), [[] for _ in range(n)]
        unit = [[(i, one)] for i in range(n)]
        still = [[] for _ in range(m)]
        errors = [[(n + j, one)] for j in range(m)]
        k, T, Ti = len(net), self.T, self.Ti
        out = k + 4 + len(f)
        self.ops = [linear(0, [row((0, T[i]), (n + m + i, [one])) for i in range(n)])]
        self.ops += _place(net, 1, 2)
        self.ops += [linear(0, [row((0, r)) for r in T] + errors),
                     linear(k + 1, none + [[(j, one)] for j in range(m)]), ("add", k + 2, k + 3)]
        self.ops += _place(f, k + 4, k + 5)
        if h is None:
            self.ops.append(linear(out, [row((0, r)) for r in Ti]))
            return
        d, later = 2 * n + m, out + 2
        end = later + len(f)
        self.ops += [linear(0, [row((0, r), (d, r)) for r in T] + errors), ("add", out + 1, k + 3)]
        self.ops += _place(f, later, later + 1)
        self.ops += [linear(end, unit + still),
                     linear(0, [[(d + n + i, one)] for i in range(n)] + still),
                     ("add", end + 1, end + 2)]
        slopes, last, k = _slopes(f, sizes, later, end + 3, end + 4)

        def times(a):
            return [row((0, [a * b for b in r])) for r in Ti]

        self.ops += slopes + [
            linear(0, none + unit + unit), linear(out, none + times(h) + times(h)),
            linear(end, times(h) + none + none), linear(last, none + none + times(h * h / 2)),
            ("add", k, k + 1), ("add", k + 2, k + 3), ("add", k + 4, k + 5)]

    def box(self, region):
        lo, hi = region[0], region[1]
        errors = self.V + self.E
        lo, hi = list(lo) + [-a for a in errors], list(hi) + errors
        if self.h is not None:
            drift = region[2]
            lo, hi = lo + list(drift[0]) + [-a for a in self.W], hi + list(drift[1]) + self.W
        return lo, hi

    def pack(self, region):
        """A region as in the certificate."""
        out = {"low": _lit(region[0]), "high": _lit(region[1])}
        if self.h is not None:
            for key, (lo, hi) in zip(("drift", "during"), region[2:]):
                out[key] = {"low": _lit(lo), "high": _lit(hi)}
        return out

    def graph(self, region):
        from ._graph_backward import Graph
        return Graph(self.ops, *self.box(region))

    def reach(self, S, entries, parts):
        """Bounds of some entries of the output of a step, disturbance included, over the box of
        ``S``: the lower and the upper ends, in floating point."""
        import numpy as np
        rows = [2 * i + s for i in entries for s in (0, 1)]
        wide = np.where(S.hi > S.lo, S.hi - S.lo, 1.0)
        uses, old = self.parts.get((entries[0], parts), (0, []))
        if old and uses < _SHARED:
            todo = [_Part(S, S.lo + a * wide, np.minimum(S.lo + b * wide, S.hi)) for a, b in old]
        else:
            uses, todo = 0, [_Part(S, S.lo, S.hi)]
        total: list = []
        first = None
        while uses == 0 and len(todo) < parts:
            top = np.array([P.top[rows] for P in todo])
            width = top.max(0)[::2] + top.max(0)[1::2] + 1e-12
            first = width if first is None else first
            total.append((width / first).sum())
            if (parts <= _PARTS and len(total) > _STILL
                    and total[-_STILL - 1] - total[-1] < _SAME * total[-1]):
                break
            # the end that would gain most from a cut of the part that gives it
            worst, second = top.max(0), np.sort(top, 0)[-2] if len(todo) > 1 else top[0] * 0 - 1e9
            gain = np.minimum(worst - second, np.repeat(width, 2)) / np.repeat(width, 2)
            at = top.argmax(0)
            k = int(np.bincount(at, 1 + gain).argmax())
            two = todo.pop(k).halves(S, [r for r, a in zip(rows, at) if a == k])
            if two is None:
                break
            todo += two[0]
        self.parts[entries[0], parts] = uses + 1, [
            ((P.lo - S.lo) / wide, (P.hi - S.lo) / wide) for P in todo]
        top = np.array([P.top[rows] for P in todo]).max(0)
        push = np.array([float(self.push[i % self.n]) for i in entries])
        return -top[1::2] - push, top[::2] + push

    def stage(self, region, parts, target=None):
        """The region with the box of the change during a period and the region that holds the state
        during the period, for a differential equation: this one also holds the region ``target``
        of the next sample."""
        import numpy as np
        lo, hi = region[0], region[1]
        if self.h is None:
            return lo, hi
        n = self.n
        tiny = Fraction(1, 10 ** 6)
        # a guess from states that move, then what the bounds give
        z, *rest = self.sample(region, 2000)
        with np.errstate(all="ignore"):
            move = self.after(z, *rest) - z
        if not np.isfinite(move).all():
            raise ValueError("the state goes to infinity within a period")
        wide = 1 + 3 * _DRIFT_ROOM
        drift = ([_below(wide * min(x, 0.0)) - tiny for x in move.min(0)],
                 [_above(wide * max(x, 0.0)) + tiny for x in move.max(0)])
        for _ in range(30):
            S = self.graph((lo, hi, drift))
            a, b = self.reach(S, range(n), max(1, parts // 8))
            if all(a[i] >= drift[0][i] and b[i] <= drift[1][i] for i in range(n)):
                break
            if not max(abs(a).max(), abs(b).max()) < 1e6:
                raise ValueError(_TOO_WIDE)
            room = _DRIFT_ROOM * (b.clip(0) - a.clip(None, 0))
            drift = ([_below(min(x, 0.0) - r) - tiny for x, r in zip(a, room)],
                     [_above(max(x, 0.0) + r) + tiny for x, r in zip(b, room)])
        else:
            raise ValueError(_TOO_WIDE)
        a, b = self.reach(S, range(n, 2 * n), max(1, parts // 2))
        room = _SLACK * (b - a)
        after = target or (lo, hi)
        during = ([min(x, t, _below(y - r)) for x, t, y, r in zip(lo, after[0], a, room)],
                  [max(x, t, _above(y + r)) for x, t, y, r in zip(hi, after[1], b, room)])
        return lo, hi, drift, during

    def next(self, stage, parts):
        """A box around the states that follow those of a region."""
        n = self.n
        return self.reach(self.graph(stage), range(n) if self.h is None else range(2 * n, 3 * n),
                          parts)

    def prove(self, region, target, max_leaves):
        """The proof that ``region`` goes into ``target``."""
        import numpy as np

        from ._backward import MARGIN
        boxes = [target] if self.h is None else [region[2], region[3], target]
        ends = [(b[1][i] - p, -b[0][i] - p) for b in boxes for i, p in enumerate(self.push)]
        ends = np.array([float(a) for pair in ends for a in pair])
        S = self.graph(region)
        out, todo, leaves = [], [((), _Part(S, S.lo, S.hi))], 0
        while todo:
            path, P = todo.pop()
            fail = np.nonzero(P.top > ends - MARGIN * (1 + np.abs(ends)))[0]
            if not len(fail):
                out += S.prefix() + [{"backward": [{}] * len(ends)}]
                leaves += 1
                continue
            two = None
            if path in self.cuts:           # the cut of the region before, at the same place
                j, at = self.cuts[path]
                v = float(f"{P.lo[j] + at * (P.hi[j] - P.lo[j]):.9g}")
                if P.lo[j] < v < P.hi[j]:
                    two = P.cut(S, j, v), j, v
            two = two or P.halves(S, fail)
            if two is None or leaves + len(todo) + 2 > max_leaves:
                raise ValueError("no proof found for a step: the region may be kept by almost "
                                 "nothing, or larger max_leaves are needed")
            (a, b), j, v = two
            self.cuts[path] = j, (v - P.lo[j]) / (P.hi[j] - P.lo[j])
            out.append({"split": [0, j], "value": v})
            todo += [(path + (1,), b), (path + (0,), a)]
        return out

    def settle(self, region, target, max_leaves):
        """The region with what a period needs (``stage``), and the proof that it goes into
        ``target``: with finer boxes of a period where the first ones are too wide."""
        try:
            stage = self.stage(region, _PARTS, target)
            return stage, self.prove(stage, target, max_leaves)
        except ValueError:
            if self.h is None:
                raise
        stage = self.stage(region, 4 * _PARTS, target)
        return stage, self.prove(stage, target, max_leaves)

    def sample(self, region, count):
        """States of the region, corners first, with errors and a disturbance: arrays by rows."""
        import numpy as np
        rng = np.random.default_rng(0)
        n, m = self.n, self.m
        lo = [float(a) for a in list(region[0]) + [-a for a in self.V + self.E + self.W]]
        hi = [float(a) for a in list(region[1]) + self.V + self.E + self.W]
        lo, hi = np.array(lo), np.array(hi)
        t = rng.random((count, len(lo)))
        t[:count // 2] = np.round(t[:count // 2])
        t[count // 4:count // 2, :n] = rng.random((count // 2 - count // 4, n))
        x = lo + (hi - lo) * t
        return x[:, :n], x[:, n:n + m], x[:, n + m:2 * n + m], x[:, 2 * n + m:]

    def after(self, z, v, e, w):
        """The coordinates of the state after a step or a period, in floating point (a method of
        fourth order, 16 steps), with the disturbance held."""
        import numpy as np

        from ._graph_backward import Graph
        T, Ti = (np.array([[float(a) for a in row] for row in M]) for M in (self.T, self.Ti))
        box = [0] * self.n
        net = Graph(self.net, box, box)
        plant = Graph(self.f, box + [0] * self.m, box + [0] * self.m)
        x = z @ T.T
        u = net.run(x + e)[-1] + v

        def f(x):
            return plant.run(np.concatenate([x, u], 1))[-1] + w

        if self.h is None:
            return f(x) @ Ti.T
        h = float(self.h) / 16
        for _ in range(16):
            k1 = f(x)
            k2 = f(x + h / 2 * k1)
            k3 = f(x + h / 2 * k2)
            x = x + h / 6 * (k1 + 2 * k2 + 2 * k3 + f(x + h * k3))
        return x @ Ti.T

    def attack(self, region, target):
        """Looks for a state that leaves."""
        import numpy as np
        z, *rest = self.sample(region, 4000)
        with np.errstate(all="ignore"):
            y = self.after(z, *rest)
        lo, hi = (np.array([float(a) for a in side]) for side in target[:2])
        over = np.maximum(y - hi, lo - y) / (1e-9 + hi - lo)
        k, i = np.unravel_index(over.argmax(), over.shape)
        if over[k, i] > 1e-6:
            x = [sum((a * Fraction(float(b)) for a, b in zip(row, z[k])), Fraction(0))
                 for row in self.T]
            when = "at the next step" if self.h is None else "at the next sample"
            raise GraphCounterexample(
                x, f"the state {[round(float(a), 6) for a in x]} may leave: coordinate {i} of the "
                   f"region becomes {y[k, i]:.6g} {when}, outside [{lo[i]:.6g}, {hi[i]:.6g}]")


def _below(x):
    """A short fraction at most ``x``."""
    return Fraction(math.floor(x * 10 ** 6), 10 ** 6)


def _above(x):
    """A short fraction at least ``x``."""
    return Fraction(math.ceil(x * 10 ** 6), 10 ** 6)


def _make(A, B, plant, period, nodes, n, disturbance, command_error, measurement_error, basis,
          offset):
    if plant is None:
        if A is None or B is None or period is not None:
            raise ValueError("give A and B, or plant (which may have a period)")
        return _Loop(A, B, nodes, disturbance, command_error, measurement_error, basis, offset)
    if A is not None or B is not None or offset is not None:
        raise ValueError("plant: it replaces A, B and offset")
    return _PlantLoop(plant, period, nodes, n, disturbance, command_error, measurement_error, basis)


def neural_loop_regions(*, A: Sequence[Sequence] | None = None, B: Sequence[Sequence] | None = None,
                        plant: Sequence[dict] | None = None, period=None, nodes: Sequence[dict],
                        start: tuple[Sequence, Sequence], disturbance: Sequence | None = None,
                        command_error: Sequence | None = None,
                        measurement_error: Sequence | None = None,
                        basis: Sequence[Sequence] | None = None, offset: Sequence | None = None,
                        max_regions: int = 50) -> list[tuple[list, list]]:
    """A chain of regions from ``start``, a pair of the lower and the upper ends of a box in the
    coordinates of ``basis``, for ``neural_loop_certificate``: each one holds the states sampled
    after the one before, with a little room, until they shrink no more. A guess: the certificate
    proves it, or fails.

    For a ``plant`` given by its operations (see ``neural_loop_certificate``), the regions come from
    bounds, and a chain that would leave ``start`` raises ``ValueError``."""
    import numpy as np

    from ._graph_backward import Graph

    loop = _make(A, B, plant, period, nodes, len(start[0]), disturbance, command_error,
                 measurement_error, basis, offset)
    rng = np.random.default_rng(0)
    out = [([_exact(a) for a in start[0]], [_exact(a) for a in start[1]])]
    while plant is not None and len(out) < max_regions:
        lo, hi = out[-1]
        for parts in (_PARTS, 4 * _PARTS):          # more when the bounds are not good enough
            a, b = loop.next(loop.stage(out[-1], parts), parts)
            room = _SLACK * (b - a)
            new = [_below(x) for x in a - room], [_above(x) for x in b + room]
            leaves = (any(x < y for x, y in zip(new[0], lo))
                      or any(x > y for x, y in zip(new[1], hi)))
            if not leaves:
                break
            loop.attack(out[-1], out[-1])
        if leaves:
            if len(out) > 1:
                break
            raise ValueError("start: the bounds of the next states are not inside it: "
                             f"{[[round(float(x), 6) for x in side] for side in new]}")
        old = sum(b - a for a, b in zip(lo, hi))
        if sum(b - a for a, b in zip(*new)) > old * (1 - _ROOM):
            break
        out.append(new)
    if plant is not None:
        return out
    while len(out) < max_regions:
        lo, hi = loop.box(out[-1])
        S = Graph(loop.ops, lo, hi)
        t = rng.random((20000, len(lo)))
        t[:10000] = np.round(t[:10000])                 # corners, then the inside
        y = S.run(S.lo + (S.hi - S.lo) * t)[-1]
        low, high = [], []
        for i in range(loop.n):
            a, b = Fraction(float(y[:, i].min())), Fraction(float(y[:, i].max()))
            room = _ROOM * (b - a)
            low.append(max(out[-1][0][i], (a - room).limit_denominator(10 ** 6)))
            high.append(min(out[-1][1][i], (b + room).limit_denominator(10 ** 6)))
        old = sum((b - a for a, b in zip(*out[-1])), Fraction(0))
        if sum((b - a for a, b in zip(low, high)), Fraction(0)) > old * (1 - _ROOM):
            break
        out.append((low, high))
    return out


def neural_loop_certificate(*, A: Sequence[Sequence] | None = None,
                            B: Sequence[Sequence] | None = None,
                            plant: Sequence[dict] | None = None, period=None,
                            nodes: Sequence[dict],
                            regions: Sequence[tuple[Sequence, Sequence]],
                            limits: Sequence | None = None, disturbance: Sequence | None = None,
                            command_error: Sequence | None = None,
                            measurement_error: Sequence | None = None,
                            basis: Sequence[Sequence] | None = None,
                            offset: Sequence | None = None, max_leaves: int = 4096,
                            name: str | None = None) -> dict:
    """A ``neural-loop`` certificate for ``x⁺ = A x + B (net(x + e) + v) + w + offset``, with the
    controller ``nodes`` (as in ``net_graph_bounds_certificate``) and ``|w|``, ``|v|``, ``|e|``
    bounded by ``disturbance``, ``command_error`` and ``measurement_error``.

    ``plant``, a list of operations like ``nodes``, replaces ``A``, ``B`` and ``offset`` for a plant
    that is not linear: node 0 is the state followed by the applied command, and the last node has
    one entry per state, the next state (``x⁺ = plant(x, net(x + e) + v) + w``). With ``period``
    (the time between two samples) it is the speed of the state: ``x' = plant(x, u) + w(t)``, the
    command ``u = net(x + e) + v`` of each sample being held until the next one, and ``w(t)`` any
    disturbance within its bounds at each instant. Then the plant has only affine maps, ``add``,
    ``mul``, ``square``, ``exp``, ``reciprocal``, ``sin`` and ``cos``.

    ``regions`` is a chain of pairs ``(low, high)``: the states ``T z`` with ``z`` between them and
    ``T`` the ``basis`` (default: the identity). Each region must go into the next one, and the last
    one into itself (``neural_loop_regions`` finds such chains). ``limits``, pairs ``(a, b)``, are
    claims ``a · x ≤ b`` on the state at every time.

    Raises ``GraphCounterexample`` when a state found leaves its region (its ``input`` is that
    state), and ``ValueError`` when no proof is found within ``max_leaves`` leaves for a step, or
    when a limit does not hold in a region."""
    loop = _make(A, B, plant, period, nodes, len(regions[0][0]), disturbance, command_error,
                 measurement_error, basis, offset)
    Ss: list = [([_exact(a) for a in lo], [_exact(a) for a in hi]) for lo, hi in regions]
    if plant is not None:
        pairs = list(zip(Ss, Ss[1:] + Ss[-1:]))
        for S, target in pairs:
            loop.attack(S, target)
        Ss, proofs = map(list, zip(*(loop.settle(S, target, max_leaves) for S, target in pairs)))
    lims = [([_exact(a) for a in a_], _exact(b)) for a_, b in limits or []]
    for i, (a, b) in enumerate(lims):
        g = [sum((a[r] * loop.T[r][j] for r in range(loop.n)), Fraction(0)) for j in range(loop.n)]
        for k, (lo, hi) in enumerate(S[-1] if period is not None else S for S in Ss):
            top = sum((v * (h if v >= 0 else l) for v, l, h in zip(g, lo, hi)), Fraction(0))
            if top > b:
                raise ValueError(f"limits[{i}]: a state of region {k} reaches {float(top):.6g}, "
                                 f"above {float(b):.6g}")
    if plant is None:
        proofs = [loop.prove(S, Ss[min(k + 1, len(Ss) - 1)], max_leaves) for k, S in enumerate(Ss)]
    cert: dict = {"kind": "neural-loop"}
    if plant is None:
        cert["A"], cert["B"] = _lit(loop.A), _lit(loop.B)
        if offset is not None:
            cert["offset"] = _lit(loop.c)
    else:
        cert["plant"] = [{k: _lit(v) for k, v in o.items()} for o in plant]
        if period is not None:
            cert["period"] = _lit(loop.h)
    cert["nodes"] = [{k: _lit(v) for k, v in o.items()} for o in nodes]
    for key, given, v in (("disturbance", disturbance, loop.W),
                          ("commandError", command_error, loop.V),
                          ("measurementError", measurement_error, loop.E)):
        if given is not None:
            cert[key] = _lit(v)
    if basis is not None:
        cert["basis"], cert["inverse"] = _lit(loop.T), _lit(loop.Ti)
    cert["regions"] = [loop.pack(S) for S in Ss]
    if lims:
        cert["limits"] = [{"weights": _lit(a), "bound": _lit(b)} for a, b in lims]
    cert["proofs"] = proofs
    if name is not None:
        cert["name"] = name
    return cert
