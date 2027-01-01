"""Finite elements with a saturating material on triangles, and the ``nonlinear-tri-error``
certificate.

The model: ``-div (nu(|grad u|^2) grad u - F) = f`` on a region made of triangles. The usual example
is the magnetic field in the cross-section of a long machine: ``u`` is the vector potential along
the axis (Wb/m), ``|grad u|`` the flux density ``B`` (T), ``nu`` the reluctivity of air or steel,
``f`` the current density (A/m²) and ``F`` the magnets. A material is a dict: ``start``, the
coefficient at slope 0, and ``knots``, points ``(s, nu)`` with ``s = |grad u|^2``; between two
points ``nu`` is linear in ``s``, and constant after the last. ``magnetic_curve`` makes one from
points ``(B, H)``.

``tri_law_fem`` solves the model with linear elements (Newton's method, floats, not trusted).
``tri_law_certificate`` turns its answer, or the node values of any other solver with linear
elements, into a certificate. The Lean checker then proves a bound on the error and a range for the
energy of the field (``Englib.Core.FiniteElement.TriLaw``).

**The balanced flux.** It is the field of the simplest kind (Raviart–Thomas) closest to the flux of
the computed solution that carries the load exactly. It is found with one linear system, one unknown
per side (the elements of Crouzeix and Raviart); then it is rounded, and made exact by passing what
is left of the balance from one triangle to the next, down to a fixed side.
"""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _rat, read_fraction
from .tri import _nx, _per_triangle, _poly, _solve_rows, _value, tri_boundary

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "VACUUM_RELUCTIVITY",
    "linear_material",
    "magnetic_curve",
    "tri_law_certificate",
    "tri_law_fem",
]

#: The reluctivity of vacuum and, nearly, of air, in m/H: 1 / (4 pi 1e-7), rounded. The constant
#: 4 pi 1e-7 H/m was exact until 2019; the measured value differs by less than 1 part in 10^9.
VACUUM_RELUCTIVITY = Fraction("795774.715")

#: How far the bound computed in floats is raised, so that the checker's exact one stays below it.
_TOL_MARGIN = 1e-6
#: How close a material stays to the straight lines between the points of a curve.
_CLOSE = 0.01
#: Steps in which the checker looks for a larger growth of the flux (``SecantLaw.steps``).
_STEPS = 16
#: Newton's method: largest number of steps, and of halvings of one step.
_NEWTON, _HALVINGS = 60, 40
#: Newton's method stops when the energy falls by less than this part of its size.
_STILL = 1e-15


def linear_material(nu) -> dict:
    """A material with a constant coefficient, such as air or copper."""
    return {"start": nu, "knots": []}


def magnetic_curve(points, *, digits=12) -> dict:
    """The material of a magnetisation curve given by points ``(B, H)`` with growing ``B > 0`` (T
    and A/m): straight lines between the points, and from ``(0, 0)`` to the first.

    A material holds the reluctivity ``H / B``, linear in ``B²`` between its points, so the lines
    are followed with more points where they are needed: until ``H`` is within 1 % of the line, and
    grows everywhere at least half as fast as along the line. After the last point the reluctivity
    is constant: give points up to flux densities higher than any in the machine. Values are rounded
    to ``digits`` significant digits."""
    def fr(v):
        return Fraction(f"{float(v):.{digits - 1}e}")
    pts = [(read_fraction(b), read_fraction(h)) for b, h in points]
    if not pts or any(a[0] >= b[0] or a[1] >= b[1] for a, b in zip([(0, 0)] + pts, pts)):
        raise ValueError("points: need (B, H) with B and H above 0 and growing")
    knots = [(fr(pts[0][0] ** 2), fr(pts[0][1] / pts[0][0]))]
    for (b0, h0), (b1, h1) in zip(pts, pts[1:]):
        slope, parts = (h1 - h0) / (b1 - b0), 1
        while True:
            new = [knots[-1]]
            for j in range(1, parts + 1):
                b = b0 + (b1 - b0) * j / parts
                new.append((fr(b * b), fr((h0 + slope * (b - b0)) / b)))
            if all(min(v0 + 2 * d * s0, v1 + 2 * d * s1) >= slope / 2
                   and abs((v0 + v1) / 2 * b - h) <= _CLOSE * h
                   for (s0, v0), (s1, v1) in zip(new, new[1:])
                   for d in [(v1 - v0) / (s1 - s0)]
                   for b in [math.sqrt((s0 + s1) / 2)]
                   for h in [float(h0) + float(slope) * (b - float(b0))]):
                break
            parts *= 2
        knots += new[1:]
    return {"start": knots[0][1], "knots": knots}


class _Law:
    """The curve of a material, in floats, as in ``Englib.Core.FiniteElement.SecantLaw``."""

    def __init__(self, material):
        self.exact = (read_fraction(material["start"]),
                      [(read_fraction(s), read_fraction(v)) for s, v in material["knots"]])
        self.pts = [(0.0, float(self.exact[0]))] + [(float(s), float(v)) for s, v in self.exact[1]]
        if any(a[0] >= b[0] for a, b in zip(self.pts, self.pts[1:])):
            raise ValueError("knots: s must be above 0 and grow")
        self.slopes = [(b[1] - a[1]) / (b[0] - a[0]) for a, b in zip(self.pts, self.pts[1:])]
        if self.least_rise() < 0:
            raise ValueError("the flux of this material falls for a growing slope: H must grow "
                             "with B, also between the points (add points where the curve bends)")

    def at(self, s):
        """``(nu, its derivative in s, the energy per volume)``."""
        total = 0.0
        for (s0, v0), (s1, v1), b in zip(self.pts, self.pts[1:], self.slopes):
            if s <= s1:
                d = s - s0
                return v0 + b * d, b, (total + v0 * d + b * d * d / 2) / 2
            total += (v0 + v1) / 2 * (s1 - s0)
        s0, v0 = self.pts[-1]
        return v0, 0.0, (total + v0 * (s - s0)) / 2

    def least_rise(self):
        """The smallest growth of the flux with the slope."""
        out = min(v for _, v in self.pts)
        for (s0, v0), (s1, v1), b in zip(self.pts, self.pts[1:], self.slopes):
            out = min(out, v0 + 2 * b * s0, v1 + 2 * b * s1)
        return out

    def strong(self, m, t, vt):
        """Whether the flux changes at least ``m`` times as fast as the slope, seen from ``t``."""
        if m > vt or m > self.pts[-1][1] or any(2 * m > v + vt for _, v in self.pts):
            return False
        for (s0, v0), (s1, v1), b in zip(self.pts, self.pts[1:], self.slopes):
            if m <= v0 + 2 * b * s0 and m <= v1 + 2 * b * s1:
                continue
            if s1 <= t:
                if v0 > vt or v1 > vt:
                    return False
            elif t <= s0:
                if v0 < vt or v1 < vt:
                    return False
            elif not v0 <= vt <= v1:
                return False
        return True

    def best(self, t):
        """The growth the checker finds for the slope ``t`` (``SecantLaw.best``)."""
        vt = self.at(t)[0]
        lo, hi = self.least_rise(), (min(v for _, v in self.pts) + vt) / 2
        if hi > lo:
            for j in range(_STEPS, 0, -1):
                m = lo + (hi - lo) * j / _STEPS
                if self.strong(m * (1 - 1e-12), t, vt):
                    return m
        return lo


class _Model:
    """The mesh, the materials and the loads, in floats."""

    def __init__(self, P, triangles, laws, material, F, loads):
        self.T, self.n = triangles, len(triangles)
        self.laws, self.mat = laws, material
        self.F, self.loads = [float(v) for v in F], [(float(x), float(y)) for x, y in loads]
        self.Q = [[tuple(float(v) for v in P[nd]) for nd in t] for t in triangles]
        self.area, self.N = [], []
        for k, Q in enumerate(self.Q):
            J = ((Q[1][0] - Q[0][0]) * (Q[2][1] - Q[0][1])
                 - (Q[2][0] - Q[0][0]) * (Q[1][1] - Q[0][1]))
            if J <= 0:
                raise ValueError(f"triangle {k}: corners must go counterclockwise")
            self.area.append(J / 2)
            # Side i goes from corner i to the next: its normal out, times its length.
            self.N.append([(Q[_nx(i)][1] - Q[i][1], Q[i][0] - Q[_nx(i)][0]) for i in range(3)])

    def grads(self, k):
        """The slopes of the three corner functions: corner ``i`` is opposite side ``i + 1``."""
        N, A = self.N[k], 2 * self.area[k]
        return [(-N[_nx(i)][0] / A, -N[_nx(i)][1] / A) for i in range(3)]

    def slope(self, U, k):
        g = self.grads(k)
        u = [U[nd] for nd in self.T[k]]
        return (sum(u[i] * g[i][0] for i in range(3)), sum(u[i] * g[i][1] for i in range(3)))

    def energy(self, U):
        """The total energy of the field less the work of the loads."""
        out = 0.0
        for k in range(self.n):
            q = self.slope(U, k)
            w = self.laws[self.mat[k]].at(q[0] ** 2 + q[1] ** 2)[2]
            out += self.area[k] * (w - self.loads[k][0] * q[0] - self.loads[k][1] * q[1]
                                   - self.F[k] * sum(U[nd] for nd in self.T[k]) / 3)
        return out

    def newton(self, U, held):
        """Node values with the least energy, from a first guess that is right at ``held``."""
        free = [nd for nd in range(len(U)) if nd not in held]
        col = {nd: r for r, nd in enumerate(free)}
        here = self.energy(U)
        for _ in range(_NEWTON):
            K = [{} for _ in free]
            rhs = [0.0] * len(free)
            for k, t in enumerate(self.T):
                q, g, A = self.slope(U, k), self.grads(k), self.area[k]
                nu, d, _ = self.laws[self.mat[k]].at(q[0] ** 2 + q[1] ** 2)
                flux = (nu * q[0] - self.loads[k][0], nu * q[1] - self.loads[k][1])
                along = [q[0] * v[0] + q[1] * v[1] for v in g]
                for r in range(3):
                    row = col.get(t[r])
                    if row is None:
                        continue
                    rhs[row] += self.F[k] * A / 3 - A * (flux[0] * g[r][0] + flux[1] * g[r][1])
                    for s in range(3):
                        c = col.get(t[s])
                        if c is not None:
                            K[row][c] = K[row].get(c, 0.0) + A * (
                                nu * (g[r][0] * g[s][0] + g[r][1] * g[s][1])
                                + 2 * max(d, -nu / (2 * (q[0] ** 2 + q[1] ** 2) + 1e-300) / 2)
                                * along[r] * along[s])
            for r, row in enumerate(K):
                if not row:                          # a node that no triangle uses
                    row[r] = 1.0
            step = _solve_rows(K, rhs) if free else []
            gain = sum(a * b for a, b in zip(step, rhs))
            x = 1.0
            for _ in range(_HALVINGS):
                V = list(U)
                for nd, r in col.items():
                    V[nd] += x * step[r]
                there = self.energy(V)
                if there <= here - 1e-4 * x * gain:
                    break
                x /= 2
            else:
                break                                # as low as floats can tell
            U, drop, here = V, here - there, there
            if drop <= _STILL * abs(here):
                break
        return U


def _fixed_nodes(P, triangles, fixed, gp):
    return {nd: _value(gp, *P[nd]) for k, i in fixed for nd in (triangles[k][i],
                                                               triangles[k][_nx(i)])}


def tri_law_fem(*, nodes, triangles, materials, material, f, fixed, f_cells=None, loads=None,
                g=None):
    """Linear finite elements for ``-div (nu(|grad u|^2) grad u - F) = f``, with ``u = g`` on the
    ``fixed`` sides (pairs ``(triangle, side)``) and nothing flowing across the other sides on the
    edge. ``materials`` is a list of materials and ``material`` the index of the one of each
    triangle; ``loads`` holds ``F = (Fx, Fy)`` per triangle. Newton's method finds the field with
    the least energy. Returns the value of the solution at each node (floats)."""
    n, gp = len(triangles), _poly(g)
    P = [(Fraction(x), Fraction(y)) for x, y in nodes]
    held = _fixed_nodes(P, triangles, fixed, gp)
    M = _Model(P, triangles, [_Law(v) for v in materials], material,
               _per_triangle(f, f_cells, n), _per_triangle((0, 0), loads, n))
    return M.newton([float(held.get(nd, 0)) for nd in range(len(P))], held)


def _rounder(values, digits):
    """A function that rounds to ``digits`` digits of the largest of ``values``."""
    big = max((abs(float(v)) for v in values), default=0.0) or 1.0
    unit = Fraction(10) ** (digits - 1 - math.floor(math.log10(big)))
    return lambda v: v if isinstance(v, (int, Fraction)) else round(Fraction(v) * unit) / unit


def tri_law_certificate(*, nodes, triangles, materials, material, f, U, fixed, f_cells=None,
                        loads=None, g=None, tol=None, energy=True, digits=10) -> dict:
    """A ``nonlinear-tri-error`` certificate from the values ``U`` of a linear finite element
    solution at the nodes (``tri_law_fem`` gives them, or any other solver). The other arguments
    are those of ``tri_law_fem``; every side on the edge that is not in ``fixed`` is written as
    insulated.

    The bound found is ``tol`` unless one is given: the checker proves
    ``Σ ∫ m |grad u - grad u_h|^2 <= tol^2``, with ``m`` the growth of the flux of the material seen
    from the computed slope. With ``energy``, the certificate also claims the range of the total
    energy ``Σ ∫ (W - F . grad u - f u)``, with ``W`` the energy per volume of the material.

    Coordinates, node values and flows given as floats are rounded to ``digits`` digits of the
    largest of each."""
    n = len(triangles)
    triangles = [list(t) for t in triangles]
    fx = _rounder([v for p in nodes for v in p], digits)
    P = [(fx(x), fx(y)) for x, y in nodes]
    laws = [_Law(v) for v in materials]
    F = [read_fraction(v) for v in _per_triangle(f, f_cells, n)]
    L = [tuple(read_fraction(v) for v in p) for p in _per_triangle((0, 0), loads, n)]
    gp, fixed = _poly(g), sorted(tuple(x) for x in fixed)
    edge = set(tri_boundary(triangles))
    if not fixed or set(fixed) - edge:
        raise ValueError("fixed: need at least one side, and only sides on the edge")
    if len(U) != len(P):
        raise ValueError(f"need one value per node ({len(P)}), got {len(U)}")
    held = _fixed_nodes(P, triangles, fixed, gp)
    fu = _rounder(U, digits)
    Uq = [held[nd] if nd in held else fu(v) for nd, v in enumerate(U)]
    M = _Model(P, triangles, laws, material, F, L)
    Uf = [float(v) for v in Uq]
    flux, grow = [], []                              # of the computed solution
    for k in range(n):
        q = M.slope(Uf, k)
        s = q[0] ** 2 + q[1] ** 2
        nu = laws[material[k]].at(s)[0]
        flux.append((nu * q[0] - M.loads[k][0], nu * q[1] - M.loads[k][1]))
        grow.append(laws[material[k]].best(s))
        if grow[-1] <= 0:
            raise ValueError(f"triangle {k}: the flux of its material does not grow with the slope")
    flow = _balanced(P, M, flux, grow, F, set(fixed), digits)
    eta2 = 0.0
    for k in range(n):
        Q, w, A = M.Q[k], [float(v) for v in flow[k]], M.area[k]
        at = [[sum(w[i] * (p[j] - Q[(i + 2) % 3][j]) for i in range(3)) / (2 * A) - flux[k][j]
               for j in range(2)] for p in Q]
        s = [sum(v[j] for v in at) for j in range(2)]
        eta2 += A / 12 * (sum(x * x + y * y for x, y in at) + s[0] ** 2 + s[1] ** 2) / grow[k]
    if tol is None:
        tol = Fraction(f"{max(math.sqrt(eta2), 1e-300) * (1 + _TOL_MARGIN):.9e}")
    tol = read_fraction(tol)
    cert = {"kind": "nonlinear-tri-error",
            "nodes": [[_rat(x), _rat(y)] for x, y in P],
            "triangles": triangles,
            "materials": [{"start": _rat(w.exact[0]),
                           "knots": [[_rat(s), _rat(v)] for s, v in w.exact[1]]} for w in laws],
            "material": list(material),
            "f": _rat(F[0]),
            "u": [_rat(v) for v in Uq],
            "flow": [[_rat(v) for v in w] for w in flow],
            "fixed": [list(x) for x in fixed],
            "insulated": [list(x) for x in sorted(edge - set(fixed))],
            "tol": _rat(tol)}
    if any(v != F[0] for v in F):
        cert["fCells"] = [_rat(v) for v in F]
    if any(x or y for x, y in L):
        cert["loads"] = [[_rat(x), _rat(y)] for x, y in L]
    if gp:
        from .tri import _json
        cert["g"] = _json(gp)
    if energy:
        pot = M.energy(Uf)
        slack = _TOL_MARGIN * (abs(pot) + float(tol) ** 2)
        low = pot - float(tol) ** 2 / 2 - slack
        cert["energy"] = {"lo": _rat(Fraction(f"{low:.11e}")),
                          "hi": _rat(Fraction(f"{pot + slack:.11e}"))}
    return cert


def _balanced(P, M, flux, grow, F, fixed, digits):
    """The flows out through the sides of each triangle, of the balanced field closest to ``flux``
    (with the weight ``1 / grow``): exact fractions that balance the load ``F`` exactly."""
    ids, sides, other = {}, [], {}
    at = {}
    for k, t in enumerate(M.T):
        for i in range(3):
            key = tuple(sorted((t[i], t[_nx(i)])))
            at.setdefault(key, []).append((k, i))
    for key, who in at.items():
        if len(who) > 2:
            raise ValueError(f"nodes {key}: {len(who)} triangles share this side")
        for sg, x in zip((1, -1), who):
            ids[x] = (len(sides), sg)
        if len(who) == 2:
            other[who[0]], other[who[1]] = who[1], who[0]
        sides.append(who)
    # One unknown per side that is not fixed: the function of Crouzeix and Raviart.
    col = {r: c for c, r in enumerate(r for r, who in enumerate(sides) if who[0] not in fixed)}
    K, rhs = [{} for _ in col], [0.0] * len(col)
    for k in range(M.n):
        N, A = M.N[k], M.area[k]
        for i in range(3):
            r = col.get(ids[(k, i)][0])
            if r is None:
                continue
            rhs[r] += M.F[k] * A / 3 - flux[k][0] * N[i][0] - flux[k][1] * N[i][1]
            for j in range(3):
                c = col.get(ids[(k, j)][0])
                if c is not None:
                    K[r][c] = K[r].get(c, 0.0) + grow[k] * (N[i][0] * N[j][0]
                                                            + N[i][1] * N[j][1]) / A
    w = _solve_rows(K, rhs) if col else []
    found = [0.0] * len(sides)
    for k in range(M.n):
        N, A = M.N[k], M.area[k]
        x = [w[col[ids[(k, i)][0]]] if ids[(k, i)][0] in col else 0.0 for i in range(3)]
        d = [flux[k][j] + grow[k] * sum(x[i] * N[i][j] for i in range(3)) / A for j in range(2)]
        for i in range(3):
            r, sg = ids[(k, i)]
            found[r] += sg * (d[0] * N[i][0] + d[1] * N[i][1] - M.F[k] * A / 3) / len(sides[r])
    fr = _rounder(found, digits)
    flow = [fr(v) if len(who) == 2 or who[0] in fixed else Fraction(0)
            for v, who in zip(found, sides)]
    # Make the balance exact, along a tree of triangles grown from the fixed sides.
    parent, order = {}, []
    for k, i in sorted(fixed):
        if k not in parent:
            parent[k] = (ids[(k, i)], None)
            order.append(k)
    for k in order:
        for i in range(3):
            o = other.get((k, i))
            if o is not None and o[0] not in parent:
                parent[o[0]] = (ids[o], k)
                order.append(o[0])
    if len(order) < M.n:
        raise ValueError("a part of the region has no fixed side")
    left = []
    for k, t in enumerate(M.T):
        (x0, y0), (x1, y1), (x2, y2) = (P[nd] for nd in t)
        area = ((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)) / 2
        left.append(-F[k] * area - sum(sg * flow[r] for r, sg in (ids[(k, i)] for i in range(3))))
    for k in reversed(order):
        (r, sg), p = parent[k]
        flow[r] += sg * left[k]
        if p is not None:
            left[p] += left[k]
    return [[ids[(k, i)][1] * flow[ids[(k, i)][0]] for i in range(3)] for k in range(M.n)]
