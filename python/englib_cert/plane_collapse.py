"""Collapse loads of plane bodies (plane strain) on triangle meshes, and the ``plane-collapse``
certificate: finite element limit analysis with a lower and an upper bound.

The body is made of a rigid, perfectly plastic material with the Mohr-Coulomb strength: cohesion
and friction angle for a soil, or without friction the shear strength ``c`` (Tresca; von Mises with
``c = yield stress / sqrt(3)``). Loads marked *live* are multiplied by a load factor;
loads marked *dead* are always there. ``plane_collapse`` solves two linear programs (needs numpy
and scipy), one for a stress field and one for a collapse mechanism, and returns the certificate
in exact fractions. The stresses are second derivatives of a stress function and the velocities
derivatives of a stream function, so that balance, continuity and constant volume hold exactly by
construction. The Lean checker then proves that the collapse load factor
lies between the two (``Englib.Core.FiniteElement.TriCollapse``).

Sides are given by their two node numbers, in either order. A force on a side is the total force
``(Fx, Fy)`` on it, per unit of thickness. A side on the edge that is not fixed, a roller or loaded
is free.
"""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _grid, fraction_text

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "plane_collapse",
]

#: Sides of the polygon that stands for the circle of the strength, in the linear programs.
_FACES, _FACES_FRICTION = 24, 48

#: How much less than the strength the stress may use, and the digits of the rounded numbers.
_MARGIN, _DIGITS = 1e-6, 10 ** 10


class _Body:
    """The mesh, its sides and its loads, with fractions."""

    def __init__(self, nodes, triangles, strength, friction, fixed, rollers, loads, body, weight):
        self.nodes = [(Fraction(str(x)), Fraction(str(y))) for x, y in nodes]
        self.tris = [list(t) for t in triangles]
        n = len(self.tris)
        for t in self.tris:
            (x0, y0), (x1, y1), (x2, y2) = (self.nodes[j] for j in t)
            if (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0) < 0:
                t[1], t[2] = t[2], t[1]
        c = strength if isinstance(strength, (list, tuple)) else [strength] * n
        self.c = [Fraction(str(v)) for v in c]
        f = friction if isinstance(friction, (list, tuple)) else [friction] * n
        self.s = [Fraction(str(v)) for v in f]
        if any(not 0 <= v < 1 for v in self.s):
            raise ValueError("friction is the sine of the friction angle: from 0 to below 1")
        self.body = tuple(Fraction(str(v)) for v in body)
        self.weight = tuple(Fraction(str(v)) for v in weight)
        directed = {(t[i], t[(i + 1) % 3]): (k, i)
                    for k, t in enumerate(self.tris) for i in range(3)}
        self.nbr = {s: directed[(b, a)] for (a, b), s in directed.items() if (b, a) in directed}
        edge = {frozenset(k): s for k, s in directed.items() if s not in self.nbr}

        def side(pair):
            s = edge.get(frozenset(pair))
            if s is None:
                raise ValueError(f"{tuple(pair)} is not a side on the edge of the mesh")
            return s

        self.kind = {s: 1 for s in edge.values()}
        self.kind.update({s: 0 for s in self.nbr})
        self.fixed = [side(p) for p in fixed]
        self.rollers = [side(p) for p in rollers]
        self.kind.update({s: 2 for s in self.fixed})
        self.kind.update({s: 3 for s in self.rollers})
        zero = (Fraction(0), Fraction(0))
        self.live, self.dead = {}, {}
        for pair, live, dead in loads:
            s = side(pair)
            self.live[s] = tuple(Fraction(str(v)) for v in live) if live else zero
            self.dead[s] = tuple(Fraction(str(v)) for v in dead) if dead else zero

    def corner(self, k, i):
        return self.nodes[self.tris[k][i % 3]]

    def d(self, k, i):
        (x0, y0), (x1, y1) = self.corner(k, i), self.corner(k, i + 1)
        return x1 - x0, y1 - y0

    def twice_area(self, k):
        (x0, y0), (x1, y1), (x2, y2) = (self.corner(k, i) for i in range(3))
        return (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)

    def gradient(self, k):
        """The factors of the three corner values in the slopes along x and along y."""
        J = self.twice_area(k)
        P = [self.corner(k, i) for i in range(3)]
        gx = [(P[(i + 1) % 3][1] - P[(i + 2) % 3][1]) / J for i in range(3)]
        gy = [(P[(i + 2) % 3][0] - P[(i + 1) % 3][0]) / J for i in range(3)]
        return gx, gy


def _add(row, j, v):
    if v:
        row[j] = row.get(j, 0) + v


def _exact(rows, x):
    """Fractions near the floats ``x`` that solve ``rows`` exactly: sparse elimination, then the
    unknowns that are no pivot are rounded and the pivots computed from them."""
    pivots, order = {}, []
    uses = {}
    for row, _ in rows:
        for j in row:
            uses[j] = uses.get(j, 0) + 1
    for row, right in rows:
        row = dict(row)
        todo = sorted((pivots[j] for j in row if j in pivots), reverse=True)
        while todo:
            at = todo.pop()
            j, other, value = order[at]
            f = row.pop(j, 0)
            if not f:
                continue
            for u, v in other.items():
                new = row.get(u, 0) - f * v
                if new:
                    if u not in row and u in pivots and pivots[u] not in todo:
                        todo.append(pivots[u])
                        todo.sort(reverse=True)
                    row[u] = new
                else:
                    row.pop(u, None)
            right -= f * value
        if not row:
            if right:
                raise ValueError("the equations have no solution (loads that cannot balance)")
            continue
        top = max(abs(v) for v in row.values())
        # Among the large factors, the unknown in the fewest equations: what rounding changes then
        # spreads least.
        j = min((u for u, v in row.items() if 10 * abs(v) >= top),
                key=lambda u: (uses[u], -abs(row[u]), u))
        f = row.pop(j)
        pivots[j] = len(order)
        order.append((j, {u: v / f for u, v in row.items()}, right / f))
    out = [_grid(float(v), _DIGITS) for v in x]
    for j, other, value in reversed(order):
        out[j] = value - sum(v * out[u] for u, v in other.items())
    return out


def _linprog(cost, eq, ub, bounds):
    """``linprog`` with sparse rows ``({unknown: factor}, right side)``."""
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix

    def matrix(rows):
        at = [(r, j, float(v)) for r, (row, _) in enumerate(rows) for j, v in row.items()]
        A = csr_matrix(([v for _, _, v in at], ([r for r, _, _ in at], [j for _, j, _ in at])),
                       (len(rows), len(cost)))
        return A, np.array([float(b) for _, b in rows])

    A_eq, b_eq = matrix(eq)
    A_ub, b_ub = matrix(ub)
    r = linprog(cost, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs-ipm")
    if r.status == 3:
        raise ValueError("the load factor has no bound: these loads never collapse the body")
    if r.status != 0:
        raise ValueError(f"the linear program was not solved: {r.message}")
    return r.x


def _faces(count):
    return [(math.cos(a), math.sin(a)) for a in
            (2 * math.pi * j / count for j in range(count))]


def _split(B):
    """The mesh with each triangle cut in three at its centre. Triangle ``3 k + i`` has side ``i``
    of triangle ``k`` as its side 0."""
    nodes = list(B.nodes)
    tris = []
    for k, t in enumerate(B.tris):
        nodes.append(tuple(sum(B.corner(k, i)[p] for i in range(3)) / 3 for p in range(2)))
        tris += [[t[i], t[(i + 1) % 3], len(nodes) - 1] for i in range(3)]
    return nodes, tris


def _mix(*parts):
    """A sum of rows: ``(factor, {unknown: factor})`` pairs."""
    out = {}
    for f, row in parts:
        for j, v in row.items():
            _add(out, j, f * v)
    return out


def _bary(P, u):
    """The weights of the direction ``u`` on the corners ``P`` of a triangle (they add to 0)."""
    ax, ay = P[1][0] - P[0][0], P[1][1] - P[0][1]
    bx, by = P[2][0] - P[0][0], P[2][1] - P[0][1]
    J = ax * by - bx * ay
    s, t = (u[0] * by - u[1] * bx) / J, (ax * u[1] - ay * u[0]) / J
    return -s - t, s, t


def _airy(B):
    """The stresses of a stress function that is cubic on each third of each triangle, with a
    continuous slope (Clough and Tocher). Any values of its unknowns give stresses that balance
    and whose forces match across every side. Returns, for each triangle of the split mesh, at
    each corner, ``(sxx, syy, sxy)`` as rows over the unknowns, and the number of unknowns."""
    nodes, tris = _split(B)
    n_nodes = len(B.nodes)
    sides = {}
    for k, t in enumerate(B.tris):
        for i in range(3):
            sides.setdefault(frozenset((t[i], t[(i + 1) % 3])), (k, i))
    slope_at = {e: 3 * n_nodes + m for m, e in enumerate(sides)}
    size = 3 * n_nodes + len(sides)
    out = []
    for k, t in enumerate(B.tris):
        P = [B.nodes[j] for j in t]
        C = nodes[n_nodes + k]
        f = [{3 * j: Fraction(1)} for j in t]

        def along(i, Q, j=t):
            """The value a third of the way from corner ``i`` to ``Q``."""
            at = 3 * j[i]
            row = {at: Fraction(1)}
            _add(row, at + 1, (Q[0] - P[i][0]) / 3)
            _add(row, at + 2, (Q[1] - P[i][1]) / 3)
            return row

        spoke = [along(i, C) for i in range(3)]
        middle, edges = [], []
        for i in range(3):
            j = (i + 1) % 3
            b210, b120 = along(i, P[j]), along(j, P[i])
            # the slope across the side, in the middle of it, is an unknown
            dx, dy = B.d(k, i)
            first = sides[frozenset((t[i], t[j]))] == (k, i)
            alpha, beta, gamma = _bary((P[i], P[j], C), (dy, -dx))
            rest = _mix((Fraction(3, 4) * alpha, f[i]),
                        (Fraction(3, 4) * beta + Fraction(3, 2) * alpha, b210),
                        (Fraction(3, 4) * alpha + Fraction(3, 2) * beta, b120),
                        (Fraction(3, 4) * beta, f[j]),
                        (Fraction(3, 4) * gamma, spoke[i]),
                        (Fraction(3, 4) * gamma, spoke[j]))
            wanted = {slope_at[frozenset((t[i], t[j]))]: Fraction(1 if first else -1)}
            m = _mix((Fraction(2, 3) / gamma, wanted), (Fraction(-2, 3) / gamma, rest))
            middle.append(m)
            edges.append((b210, b120))
        third = Fraction(1, 3)
        inner = [_mix((third, spoke[i]), (third, middle[i]), (third, middle[i - 1]))
                 for i in range(3)]
        centre = _mix(*[(third, row) for row in inner])
        for i in range(3):
            j = (i + 1) % 3
            b = {(3, 0, 0): f[i], (0, 3, 0): f[j], (0, 0, 3): centre,
                 (2, 1, 0): edges[i][0], (1, 2, 0): edges[i][1],
                 (2, 0, 1): spoke[i], (0, 2, 1): spoke[j], (1, 1, 1): middle[i],
                 (1, 0, 2): inner[i], (0, 1, 2): inner[j]}
            Q = (P[i], P[j], C)
            ux, uy = _bary(Q, (1, 0)), _bary(Q, (0, 1))
            corners = []
            for c in range(3):
                def second(u, v):
                    parts = []
                    for a1 in range(3):
                        for a2 in range(3):
                            key = [0, 0, 0]
                            for a in (c, a1, a2):
                                key[a] += 1
                            if u[a1] and v[a2]:
                                parts.append((6 * u[a1] * v[a2], b[tuple(key)]))
                    return _mix(*parts)
                corners.append((second(uy, uy), second(ux, ux),
                                {u: -v for u, v in second(ux, uy).items()}))
            out.append(corners)
    return out, size


def _stress_of(B, split, airy, size):
    """The stresses as rows over the unknowns and the load factor (unknown ``size``), with a
    fixed part: at corner ``c`` of triangle ``m``, ``(row, fixed)`` per part. The loads per area
    are balanced by direct stresses that grow along x and y."""
    nodes, tris = split
    out = []
    for m, corners in enumerate(airy):
        here = []
        for c, rows in enumerate(corners):
            x, y = nodes[tris[m][c]]
            xx, yy, xy = (dict(r) for r in rows)
            _add(xx, size, -B.body[0] * x)
            _add(yy, size, -B.body[1] * y)
            here.append(((xx, -B.weight[0] * x), (yy, -B.weight[1] * y), (xy, Fraction(0))))
        out.append(here)
    return out


def _edge_equations(B, split, stress, size):
    """The forces on the loaded sides and rollers."""
    rows = []
    for (k, i), kind in B.kind.items():
        if kind not in (1, 3):
            continue
        dx, dy = B.d(k, i)
        live, dead = B.live.get((k, i), (0, 0)), B.dead.get((k, i), (0, 0))
        for c in (0, 1):
            (xx, x0), (yy, y0), (xy, z0) = stress[3 * k + i][c]
            parts = [(_mix((dy, xx), (-dx, xy)), dy * x0 - dx * z0, live[0], dead[0]),
                     (_mix((dy, xy), (-dx, yy)), dy * z0 - dx * y0, live[1], dead[1])]
            if kind == 3:
                (r0, a0, l0, e0), (r1, a1, l1, e1) = parts
                parts = [(_mix((dx, r0), (dy, r1)), dx * a0 + dy * a1,
                          dx * l0 + dy * l1, dx * e0 + dy * e1)]
            for row, fixed, per, rest in parts:
                _add(row, size, -per)
                rows.append((row, rest - fixed))
    return rows


def _loops(B):
    """Whether the mesh is in one piece without holes (counting nodes, sides and triangles)."""
    used = {j for t in B.tris for j in t}
    sides = {frozenset((t[i], t[(i + 1) % 3])) for t in B.tris for i in range(3)}
    return len(used) - len(sides) + len(B.tris) == 1


def _lower(B):
    """A stress field with the largest load factor the linear program finds, on the split mesh."""
    if not _loops(B):
        raise ValueError("the lower bound needs a mesh in one piece without holes")
    split = _split(B)
    airy, size = _airy(B)
    stress = _stress_of(B, split, airy, size)
    eq = _edge_equations(B, split, stress, size)
    count = _FACES_FRICTION if any(B.s) else _FACES
    inside = math.cos(math.pi / count)

    def program(factor):
        """The largest factor, or, at a given factor, the most room below the strength."""
        ub = []
        for m, corners in enumerate(stress):
            limit = 2 * float(B.c[m // 3]) * inside
            slope = float(B.s[m // 3]) * inside
            for (xx, x0), (yy, y0), (xy, z0) in corners:
                for a, b in _faces(count):
                    row = _mix((a + slope, xx), (-a + slope, yy), (2 * b, xy))
                    right = limit - a * float(x0 - y0) - 2 * b * float(z0) - slope * float(x0 + y0)
                    row[size + 1] = limit
                    ub.append((row, right))
        cost = [0.0] * (size + 2)
        # one corner value and slope of the stress function are free to choose
        still = [({j: 1}, 0) for j in (0, 1, 2)]
        if factor is None:
            cost[size] = -1.0
            bounds = [(None, None)] * (size + 1) + [(0, 0)]
            return _linprog(cost, eq + still, ub, bounds)
        cost[size + 1] = -1.0
        bounds = [(None, None)] * (size + 1) + [(0, 1)]
        return _linprog(cost, eq + still + [({size: 1}, factor)], ub, bounds)

    best = program(None)[size]
    lam = Fraction(math.floor((best - abs(best) * _MARGIN) * 10 ** 7), 10 ** 7)
    x = program(lam)[:size + 1]
    s = _exact(eq + [({j: 1}, Fraction(0)) for j in (0, 1, 2)] + [({size: 1}, lam)], x)
    field = []
    for m, corners in enumerate(stress):
        here = []
        for parts in corners:
            xx, yy, xy = (sum(v * s[j] for j, v in row.items()) + fixed for row, fixed in parts)
            room = 2 * B.c[m // 3] - (xx + yy) * B.s[m // 3]
            if room < 0 or (xx - yy) ** 2 + 4 * xy ** 2 > room ** 2:
                raise ValueError("rounding took the stress above the strength; try another mesh")
            here.append([fraction_text(xx), fraction_text(yy), fraction_text(xy)])
        field.append(here)
    return {"factor": fraction_text(lam), "stress": field}


def _work(B, v, loads, per_area):
    """The work per time of the loads on the velocities ``v``."""
    return sum(f * v[j] for j, f in _work_factors(B, loads, per_area).items())


def _slips(B):
    """The sides along which slip costs work: ``(ends, factor)``, where each end is a list of
    ``(unknown, factor)`` of the slip there and ``factor`` times the sum of the two absolute
    values is the work."""
    for (k, i), kind in B.kind.items():
        if kind == 0:
            k2, i2 = B.nbr[(k, i)]
            if k2 < k:
                continue
            strength = min(B.c[k], B.c[k2])
            pairs = (((k, i), (k2, i2 + 1)), ((k, i + 1), (k2, i2)))
        elif kind == 2:
            strength = B.c[k]
            pairs = (((k, i), None), ((k, i + 1), None))
        else:
            continue
        dx, dy = B.d(k, i)
        ends = []
        for here, there in pairs:
            end = []
            for corner, sign in ((here, 1), (there, -1)):
                if corner is not None:
                    at = 6 * corner[0] + 2 * (corner[1] % 3)
                    end += [(at, sign * dx), (at + 1, sign * dy)]
            ends.append(end)
        yield ends, strength / 2


def _loss(B, v):
    """The plastic work per time of a mechanism without friction, a little more than it is."""
    total = Fraction(0)
    for k in range(len(B.tris)):
        gx, gy = B.gradient(k)
        vx, vy = [v[6 * k + 2 * i] for i in range(3)], [v[6 * k + 2 * i + 1] for i in range(3)]
        stretch = sum(gx[i] * vx[i] - gy[i] * vy[i] for i in range(3))
        shear = sum(gy[i] * vx[i] + gx[i] * vy[i] for i in range(3))
        q = stretch ** 2 + shear ** 2
        scale = 10 ** 15
        root = Fraction(math.isqrt(q.numerator * scale ** 2 // q.denominator) + 1, scale)
        total += B.c[k] * root * B.twice_area(k) / 2 if q else 0
    for ends, f in _slips(B):
        total += f * sum(abs(sum(a * v[j] for j, a in end)) for end in ends)
    return total


def _stream(B):
    """Velocities from a stream function that is quadratic on each triangle and continuous:
    ``v = (d psi / dy, -d psi / dx)``. Any values of its unknowns keep the volume and move nothing
    into or out of a neighbor. The unknowns of a run of fixed and roller sides are one and the
    same, so that nothing moves through them either. Returns the velocities as rows, ``6 k + 2 i``
    and ``6 k + 2 i + 1`` for corner ``i`` of triangle ``k``, and the number of unknowns."""
    name = {}

    def find(a):
        while name.setdefault(a, a) != a:
            name[a] = name[name[a]]
            a = name[a]
        return a

    def side(k, i):
        return frozenset((B.tris[k][i % 3], B.tris[k][(i + 1) % 3]))

    for k, i in B.fixed + B.rollers:
        for other in (B.tris[k][(i + 1) % 3], side(k, i)):
            name[find(other)] = find(B.tris[k][i])
    number = {}

    def unknown(a):
        return number.setdefault(find(a), len(number))

    rows = []
    for k, t in enumerate(B.tris):
        gx, gy = B.gradient(k)
        for c in range(3):
            slope = [{}, {}]
            for i in range(3):
                j = (i + 1) % 3
                corner = unknown(t[i])
                middle = unknown(side(k, i))
                for p, g in enumerate((gx, gy)):
                    _add(slope[p], corner, (3 if i == c else -1) * g[i])
                    if c == i:
                        _add(slope[p], middle, 4 * g[j])
                    elif c == j:
                        _add(slope[p], middle, 4 * g[i])
            rows += [slope[1], {u: -v for u, v in slope[0].items()}]
    return rows, len(number)


def _work_factors(B, loads, per_area):
    """The work per time of the loads as factors of the velocities."""
    out = {}
    for (k, i), force in loads.items():
        for j in (i, (i + 1) % 3):
            for p in range(2):
                _add(out, 6 * k + 2 * j + p, force[p] / 2)
    if any(per_area):
        for k in range(len(B.tris)):
            for i in range(3):
                for p in range(2):
                    _add(out, 6 * k + 2 * i + p, per_area[p] * B.twice_area(k) / 6)
    return out


def _claim(B, v, loss):
    """The smallest factor the mechanism ``v`` proves, rounded up, and the velocities."""
    work = _work(B, v, B.live, B.body)
    if work <= 0:
        raise ValueError("no mechanism on which the live loads do work was found")
    hi = (loss - _work(B, v, B.dead, B.weight)) / work
    hi = Fraction(math.ceil((hi + abs(hi) * Fraction(1, 10 ** 7)) * 10 ** 7), 10 ** 7)
    velocity = [[[fraction_text(v[6 * k + 2 * i]), fraction_text(v[6 * k + 2 * i + 1])]
                 for i in range(3)] for k in range(len(B.tris))]
    return {"factor": fraction_text(hi), "velocity": velocity}


#: With friction, how much more than the flow rule asks the velocities open, so that rounding does
#: not break it (the work of the live loads is 1).
_ROOM = 1e-7


def _upper_friction(B):
    """A mechanism of a body in which every triangle has friction: the flow rule is then a set of
    inequalities, and the velocities are the unknowns."""
    n = len(B.tris)
    free = 6 * n
    ub, cost = [], [0.0] * free
    sides = []                               # the sides along which a jump costs work
    for (k, i), kind in B.kind.items():
        if kind in (1,):
            continue
        dx, dy = B.d(k, i)
        if kind == 0:
            k2, i2 = B.nbr[(k, i)]
            if k2 < k:
                continue
            ends = (((k, i), (k2, i2 + 1)), ((k, i + 1), (k2, i2)))
        else:
            k2 = k
            ends = (((k, i), None), ((k, i + 1), None))
        rows = []
        for here, there in ends:
            jump = [{}, {}]
            for corner, sign in ((there, 1), (here, -1)):
                if corner is not None:
                    at = 6 * corner[0] + 2 * (corner[1] % 3)
                    _add(jump[0], at, sign * dy)
                    _add(jump[0], at + 1, -sign * dx)
                    _add(jump[1], at, sign * dx)
                    _add(jump[1], at + 1, sign * dy)
            rows.append(jump)
        sides.append((kind, k, k2, rows, float(dx * dx + dy * dy)))
    still = []
    for kind, k, k2, rows, length in sides:
        # between two materials, the one with the weaker friction, then the smaller strength
        m = min((k, k2), key=lambda t: (B.s[t], B.c[t]))
        s = float(B.s[m])
        steep = s / math.sqrt(1 - s * s) * (1 + 1e-7)
        for opening, slip in rows:
            if kind == 3:
                still.append((opening, Fraction(0)))
                continue
            for sign in (1, -1):
                row = _mix((sign * steep, {u: float(v) for u, v in slip.items()}),
                           (-1, {u: float(v) for u, v in opening.items()}))
                ub.append((row, -_ROOM * math.sqrt(length)))
            for u, v in opening.items():
                cost[u] += float(B.c[m] / B.s[m] * v / 2)
    for k in range(n):
        gx, gy = B.gradient(k)
        grows, stretch, shear = {}, {}, {}
        for i in range(3):
            u, w = 6 * k + 2 * i, 6 * k + 2 * i + 1
            _add(grows, u, float(gx[i]))
            _add(grows, w, float(gy[i]))
            _add(stretch, u, float(gx[i]))
            _add(stretch, w, -float(gy[i]))
            _add(shear, u, float(gy[i]))
            _add(shear, w, float(gx[i]))
        s = float(B.s[k]) / math.cos(math.pi / _FACES_FRICTION) * (1 + 1e-7)
        for a, b in _faces(_FACES_FRICTION):
            ub.append((_mix((s * a, stretch), (s * b, shear), (-1, grows)), -_ROOM))
        for u, v in grows.items():
            cost[u] += float(B.c[k] / B.s[k] * B.twice_area(k) / 2) * v
    live = _work_factors(B, B.live, B.body)
    for u, v in _work_factors(B, B.dead, B.weight).items():
        cost[u] -= float(v)
    x = _linprog(cost, still + [(live, Fraction(1))], ub, (None, None))
    v = [_grid(float(a), _DIGITS) for a in x]
    for opening, _ in still:                 # a roller: exactly no movement through it
        u = max(opening, key=lambda j: abs(opening[j]))
        v[u] = -sum(f * v[j] for j, f in opening.items() if j != u) / opening[u]
    loss = sum(B.c[k] / B.s[k] * _growth(B, v, k) * B.twice_area(k) / 2 for k in range(n))
    for kind, k, k2, rows, _ in sides:
        if kind == 3:
            continue
        m = min((k, k2), key=lambda t: (B.s[t], B.c[t]))
        loss += B.c[m] / B.s[m] * sum(sum(f * v[j] for j, f in o.items()) for o, _ in rows) / 2
    return _claim(B, v, loss)


def _growth(B, v, k):
    """The rate at which triangle ``k`` grows."""
    gx, gy = B.gradient(k)
    return sum(gx[i] * v[6 * k + 2 * i] + gy[i] * v[6 * k + 2 * i + 1] for i in range(3))


def _upper(B):
    """A mechanism with the smallest load factor the linear program finds."""
    if any(B.s):
        if not all(B.s):
            raise ValueError("the upper bound needs friction in every triangle or in none")
        return _upper_friction(B)
    n = len(B.tris)
    rows, free = _stream(B)
    slips = list(_slips(B))
    size = free + n + 2 * len(slips)
    cost = [0.0] * size
    ub = []

    def speed(parts):
        """``sum factor * velocity`` as a row over the unknowns."""
        return _mix(*[(f, rows[j]) for j, f in parts])

    for k in range(n):
        gx, gy = B.gradient(k)
        cost[free + k] = float(B.c[k] * B.twice_area(k) / 2)
        stretch = speed([(6 * k + 2 * i, gx[i]) for i in range(3)] +
                        [(6 * k + 2 * i + 1, -gy[i]) for i in range(3)])
        shear = speed([(6 * k + 2 * i, gy[i]) for i in range(3)] +
                      [(6 * k + 2 * i + 1, gx[i]) for i in range(3)])
        for a, b in _faces(_FACES):
            row = _mix((a, {u: float(v) for u, v in stretch.items()}),
                       (b, {u: float(v) for u, v in shear.items()}))
            row[free + k] = -1.0
            ub.append((row, 0.0))
    for m, (ends, f) in enumerate(slips):
        for e, end in enumerate(ends):
            z = free + n + 2 * m + e
            cost[z] = float(f)
            jump = speed(end)
            for sign in (1, -1):
                row = {u: sign * v for u, v in jump.items()}
                row[z] = -1
                ub.append((row, 0.0))
    live = speed(_work_factors(B, B.live, B.body).items())
    for u, v in speed(_work_factors(B, B.dead, B.weight).items()).items():
        cost[u] -= float(v)
    still = [({0: 1}, 0)]
    bounds = [(None, None)] * free + [(0, None)] * (size - free)
    x = _linprog(cost, still + [(live, Fraction(1))], ub, bounds)
    psi = [_grid(float(v), _DIGITS) for v in x[:free]]
    v = [sum(f * psi[u] for u, f in row.items()) for row in rows]
    return _claim(B, v, _loss(B, v))


def _refined(B):
    """The same body on the split mesh, on which the stresses are linear."""
    nodes, tris = _split(B)

    def ends(s):
        k, i = s
        return B.tris[k][i], B.tris[k][(i + 1) % 3]

    return _Body(nodes, tris, [c for c in B.c for _ in range(3)],
                 [f for f in B.s for _ in range(3)], [ends(s) for s in B.fixed],
                 [ends(s) for s in B.rollers], [(ends(s), B.live[s], B.dead[s]) for s in B.live],
                 B.body, B.weight)


def plane_collapse(nodes, triangles, strength, fixed=(), rollers=(), loads=(), body=(0, 0),
                   weight=(0, 0), lower=True, upper=True, friction=0) -> dict:
    """The ``plane-collapse`` certificate of a plane body.

    ``nodes``: points ``(x, y)``; ``triangles``: three node numbers each (turned counterclockwise
    if needed); ``strength``: the strength ``c``, one number or one per triangle (the shear
    strength, or with friction the cohesion times ``cos phi``); ``friction``: the sine of the
    friction angle ``phi`` (Mohr-Coulomb), 0 without friction; ``fixed`` and
    ``rollers``: sides on the edge, as pairs of nodes; ``loads``: ``(side, live, dead)`` with the
    total forces ``(Fx, Fy)`` on the side (either may be None); ``body`` and ``weight``: forces per
    area, multiplied by the load factor and always there. ``lower`` and ``upper`` choose which
    bounds to compute.

    The lower bound needs a mesh in one piece without holes (use a line of symmetry otherwise).
    With it, the certificate is on a finer mesh, each triangle cut in three at its centre.
    """
    B = _Body(nodes, triangles, strength, friction, fixed, rollers, loads, body, weight)
    low = _lower(B) if lower else None
    if lower:
        B = _refined(B)
    text = fraction_text
    cert = {
        "kind": "plane-collapse",
        "nodes": [[text(x), text(y)] for x, y in B.nodes],
        "triangles": B.tris,
        "strength": text(B.c[0]),
    }
    if any(c != B.c[0] for c in B.c):
        cert["strengthCells"] = [text(c) for c in B.c]
    if any(B.s):
        cert["friction"] = text(B.s[0])
        if any(f != B.s[0] for f in B.s):
            cert["frictionCells"] = [text(f) for f in B.s]
    if B.fixed:
        cert["fixed"] = [list(s) for s in B.fixed]
    if B.rollers:
        cert["rollers"] = [list(s) for s in B.rollers]
    if B.live:
        cert["loads"] = [{"side": list(s), "live": [text(v) for v in B.live[s]],
                          "dead": [text(v) for v in B.dead[s]]} for s in B.live]
    if any(B.body):
        cert["body"] = [text(v) for v in B.body]
    if any(B.weight):
        cert["weight"] = [text(v) for v in B.weight]
    if lower:
        cert["lower"] = low
    if upper:
        cert["upper"] = _upper(B)
    return cert
