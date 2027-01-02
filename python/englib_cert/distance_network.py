"""Producer of ``distance-network`` certificates: limits on distances between points that stand
near drawing positions and are joined by measured distances, or the proof that they do not fit."""

from __future__ import annotations

from fractions import Fraction
from math import isqrt, sqrt

from ._common import fraction_text
from .linear_range import _plain
from .sparse import _cholesky, _solve, nested_dissection

__all__ = ["distance_network_certificate"]

#: Multipliers are rounded to this denominator: any multipliers give a true bound, and short ones
#: keep the certificate small.
_ROUND = 10**9
#: The interior-point method stops when the mean product of slack and multiplier is below this
#: times the size of the limits, or after ``_STEPS`` steps.
_GAP = 1e-10
_STEPS = 80
#: A placement that misses the limits by more than this (unit of length) is taken not to exist; the
#: multipliers are then checked exactly.
_MISS = 1e-7
#: The claimed limits of a distance are written to one part in this of the unit of length.
_DIGITS = 1000


def _short(multipliers):
    """The multipliers rounded to short fractions."""
    short = {r: Fraction(y).limit_denominator(_ROUND) for r, y in enumerate(multipliers)}
    return {r: y for r, y in short.items() if y}


class _Program:
    """``least c · v`` with ``low <= a · v <= high`` for each constraint ``(a, low, high)``, by an
    interior-point method in floating point. The matrix of each step is sparse; the elimination
    order is found once."""

    def __init__(self, n, constraints, last=0):
        self.n = n
        self.constraints = constraints
        adj = [set() for _ in range(n - last)]
        for a, _, _ in constraints:
            ks = [k for k in a if k < n - last]
            for k in ks:
                adj[k].update(j for j in ks if j != k)
        self.order = nested_dissection(adj) + list(range(n - last, n))
        self.position = [0] * n
        for p, k in enumerate(self.order):
            self.position[k] = p

    def solve(self, c):
        """``(v, y)``: the point and, per constraint, its multiplier (positive: the lower limit
        counts; negative: the upper one)."""
        n = self.n
        sides = []                                  # (constraint, sign, terms, bound): a·v <= b
        for i, (a, low, high) in enumerate(self.constraints):
            if high is not None:
                sides.append((i, 1, list(a.items()), high))
            if low is not None:
                sides.append((i, -1, [(k, -q) for k, q in a.items()], -low))
        size = 1 + max((abs(b) for *_, b in sides), default=0)
        v = [0.0] * n
        slack = [max(b, 1.0) for *_, b in sides]
        z = [1.0] * len(sides)
        for _ in range(_STEPS):
            gap = sum(s * y for s, y in zip(slack, z)) / len(sides)
            dual = [float(c.get(k, 0)) for k in range(n)]
            primal = []
            for (_, _, terms, b), s, y in zip(sides, slack, z):
                value = 0.0
                for k, q in terms:
                    value += q * v[k]
                    dual[k] += q * y
                primal.append(value + s - b)
            if (gap < _GAP * size and max(map(abs, dual)) < 1e-9
                    and max(map(abs, primal)) < 1e-9 * size):
                break
            target = 0.1 * gap
            matrix = [dict() for _ in range(n)]
            rhs = [-d for d in dual]
            for (_, _, terms, _), s, y, r in zip(sides, slack, z, primal):
                weight = y / s
                push = (s * y - target - y * r) / s
                for k, q in terms:
                    rhs[k] += q * push
                    row = matrix[k]
                    for j, t in terms:
                        row[j] = row.get(j, 0.0) + weight * q * t
            shift, cols = 0.0, None
            while cols is None:                     # a tiny ridge if rounding spoils a pivot
                cols = _cholesky(n, matrix, self.order, -shift)
                shift = shift * 100 or 1e-12
            step = _solve(cols, [rhs[k] for k in self.order])
            dv = [step[self.position[k]] for k in range(n)]
            ds = [-r - sum(q * dv[k] for k, q in terms)
                  for (_, _, terms, _), r in zip(sides, primal)]
            dz = [(-(s * y - target) - y * d) / s for s, y, d in zip(slack, z, ds)]
            alpha = 1.0
            for values, moves in ((slack, ds), (z, dz)):
                for value, move in zip(values, moves):
                    if move < 0:
                        alpha = min(alpha, -0.99 * value / move)
            v = [a + alpha * d for a, d in zip(v, dv)]
            slack = [a + alpha * d for a, d in zip(slack, ds)]
            z = [a + alpha * d for a, d in zip(z, dz)]
        multipliers = [0.0] * len(self.constraints)
        for (i, sign, _, _), y in zip(sides, z):
            multipliers[i] -= sign * y
        return v, multipliers


class _Network:
    def __init__(self, dimension, at, box, distances):
        self.dim, self.at, self.box, self.distances = dimension, at, box, distances

    def leg(self, i, j):
        d = self.dim
        return [self.at[j * d + c] - self.at[i * d + c] for c in range(d)]

    def along(self, i, j):
        """``u₀ · w``, the linear part of half the change of the squared distance."""
        d, out = self.dim, {}
        for c, u in enumerate(self.leg(i, j)):
            if u:
                out[j * d + c], out[i * d + c] = _plain(u), _plain(-u)
        return out

    def drawn(self, i, j):
        return sum(u * u for u in self.leg(i, j))

    def slack(self, i, j):
        total = 0
        for c in range(self.dim):
            a, b = self.box[i * self.dim + c], self.box[j * self.dim + c]
            total += max(a[1] - b[0], b[1] - a[0]) ** 2
        return total

    def rows(self):
        return [(self.along(i, j), (low * low - self.drawn(i, j) - self.slack(i, j)) / 2,
                 (high * high - self.drawn(i, j)) / 2) for i, j, low, high in self.distances]

    def programs(self, rows):
        """The linear program over the displacements that are not fixed, the same program with one
        more unknown for how far the limits of the distances are missed, and the lengths by which
        the rows were divided to be of one size."""
        free = [k for k, (lo, hi) in enumerate(self.box) if lo != hi]
        column = {k: p for p, k in enumerate(free)}
        lengths = [sqrt(self.drawn(i, j)) or 1.0 for i, j, _, _ in self.distances]
        constraints, missed = [], []
        for (terms, low, high), d in zip(rows, lengths):
            fixed = sum(q * self.box[k][0] for k, q in terms.items() if k not in column)
            a = {column[k]: float(q) / d for k, q in terms.items() if k in column}
            low, high = float(low - fixed) / d, float(high - fixed) / d
            constraints.append((a, low, high))
            missed += [({**a, len(free): 1.0}, low, None), ({**a, len(free): -1.0}, None, high)]
        bounds = [({p: 1.0}, float(self.box[k][0]), float(self.box[k][1]))
                  for p, k in enumerate(free)]
        missed.append(({len(free): 1.0}, 0.0, None))
        return (free, _Program(len(free), constraints + bounds),
                _Program(len(free) + 1, missed + bounds, last=1), lengths)

    def conflict(self, rows, programs):
        """Multipliers that show that no placement fits, or ``None``."""
        free, _, relaxed, lengths = programs
        v, z = relaxed.solve({len(free): 1.0})
        if v[-1] <= _MISS:
            return None
        y = _short([(z[2 * r] + z[2 * r + 1]) / d for r, d in enumerate(lengths)])
        return y if self.lower(rows, {}, y) > 0 else None

    def bound(self, rows, programs, c):
        """A lower bound on ``c · w`` with its multipliers."""
        free, program, _, lengths = programs
        _, z = program.solve({p: float(c.get(k, 0)) for p, k in enumerate(free)})
        y = _short([z[r] / d for r, d in enumerate(lengths)])
        return self.lower(rows, c, y), y

    def lower(self, rows, c, y):
        """The lower bound on ``c`` that the checker computes from the multipliers ``y``."""
        rest = dict(c)
        total = Fraction(0)
        for r, value in y.items():
            terms, low, high = rows[r]
            total += value * (low if value >= 0 else high)
            for k, q in terms.items():
                rest[k] = rest.get(k, 0) - value * q
        return total + sum(q * self.box[k][0 if q >= 0 else 1] for k, q in rest.items())


def _root(value, up):
    """The square root of a non-negative fraction, rounded to ``1 / _DIGITS`` up or down."""
    scaled = value * _DIGITS * _DIGITS
    root = isqrt(scaled.numerator // scaled.denominator)
    if up and root * root != scaled:
        root += 1
    return Fraction(root, _DIGITS)


def distance_network_certificate(*, points, distances, ranges=(), dimension=2, rounds=0) -> dict:
    """A ``distance-network`` certificate.

    ``points``: ``(name, position on the drawing, how far each coordinate may be from it)``; a
    point of reference has 0 in the coordinates that are fixed. ``distances``:
    ``(name, from, to, low, high)``. ``ranges``: pairs of points, measured or not, whose distance
    is wanted. ``rounds``: how often the stated bounds of every coordinate are narrowed first,
    which tightens the ranges a little and costs two linear programs for each unknown.

    The linear programs are solved in floating point; the claims are then computed exactly from
    the multipliers, so rounding can only widen them.

    If no positions within the stated bounds meet all the distances, the certificate says so
    instead of giving ranges."""
    names = [p[0] for p in points]
    place = {name: i for i, name in enumerate(names)}
    at, box = [], []
    for _, position, within in points:
        at += [Fraction(str(x)) for x in position]
        box += [(-Fraction(str(w)), Fraction(str(w))) for w in within]
    table = [(place[a], place[b], Fraction(str(lo)), Fraction(str(hi)))
             for _, a, b, lo, hi in distances]
    net = _Network(dimension, at, box, table)
    cert = {"kind": "distance-network", "dimension": dimension,
            "points": [{"name": name, "at": [fraction_text(Fraction(str(x))) for x in position],
                        "within": [fraction_text(Fraction(str(w))) for w in within]}
                       for name, position, within in points],
            "distances": [{"name": d[0], "from": d[1], "to": d[2], "low": fraction_text(t[2]),
                           "high": fraction_text(t[3])} for d, t in zip(distances, table)]}

    def pairs(y):
        return [[r, fraction_text(v)] for r, v in sorted(y.items())]

    done = []
    for _ in range(rounds):
        rows = net.rows()
        programs = net.programs(rows)
        if net.conflict(rows, programs) is not None:
            break
        step, narrowed = [], list(net.box)
        for k, (lo, hi) in enumerate(net.box):
            if lo == hi:
                continue
            low, y_low = net.bound(rows, programs, {k: 1})
            high, y_high = net.bound(rows, programs, {k: -1})
            narrowed[k] = (max(narrowed[k][0], low), min(narrowed[k][1], -high))
            step.append({"point": names[k // dimension], "axis": k % dimension,
                         "low": pairs(y_low), "high": pairs(y_high)})
        net.box = narrowed
        done.append(step)
    if done:
        cert["rounds"] = done
    rows = net.rows()
    programs = net.programs(rows)
    found = net.conflict(rows, programs)
    if found is not None:
        cert["conflict"] = pairs(found)
        return cert
    cert["ranges"] = []
    for a, b in ranges:
        i, j = place[a], place[b]
        c = net.along(i, j)
        low, y_low = net.bound(rows, programs, c)
        high, y_high = net.bound(rows, programs, {k: -q for k, q in c.items()})
        least = max(Fraction(0), net.drawn(i, j) + 2 * low)
        most = net.drawn(i, j) - 2 * high + net.slack(i, j)
        cert["ranges"].append({"from": a, "to": b, "low": fraction_text(_root(least, False)),
                               "high": fraction_text(_root(most, True)),
                               "lowFrom": pairs(y_low), "highFrom": pairs(y_high)})
    return cert
