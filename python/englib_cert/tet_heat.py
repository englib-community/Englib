"""Heat over time in a solid part on tetrahedra, with a proved bound at every time: the
certificates ``tet-heat-error``.

The model is ``m du/dt - div (a grad u) + c u = f``: ``m`` is the heat needed to warm a unit of
volume by one degree (density times specific heat), and the rest is as in ``englib_cert.tet``, with
the same ``fixed``, ``inflow`` and ``exchange``. ``tet_heat_fem`` steps through time (any other
solver will do), ``tet_heat_certificate`` builds the certificate from the node values at each time,
and ``tet_average`` gives the weights of an average temperature, for ``goals``.

The bound adds up what each step misses, so its size follows the time step: twice as many steps
give about half of it, until the size of the tetrahedra decides. After a sudden change, such as a
face held at another temperature from time 0 on, use short steps first and longer ones later
(``heat_times``).
"""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _grid, _rat, read_fraction
from .tet import (_FACE, _TOL_MARGIN, _bound, _cells, _dot, _entering, _fixed_values, _Mesh,
                  _normals, _points, _six_volumes, tet_error_certificate)
from .tri import _one_thread, _solve_rows

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "heat_times",
    "tet_average",
    "tet_heat_certificate",
    "tet_heat_fem",
]


def heat_times(end, steps, growth=1, digits=9):
    """Times from 0 to ``end`` in ``steps`` steps, each ``growth`` times as long as the one
    before."""
    end = read_fraction(end)
    size = [float(growth) ** i for i in range(steps)]
    out, t = [Fraction(0)], 0.0
    for s in size[:-1]:
        t += s / sum(size)
        out.append(_grid(float(end) * t, 10 ** digits))
    out.append(end)
    if any(a >= b for a, b in zip(out, out[1:])):
        raise ValueError("steps too short for this number of digits")
    return out


def tet_average(nodes, tetrahedra, cells):
    """The weights for which ``Σ ∫ weight · u`` is the average of ``u`` over the tetrahedra
    ``cells`` (their numbers)."""
    cells = set(cells)
    P = [tuple(read_fraction(v) for v in p) for p in nodes]
    vol = sum(_six_volumes([P[nd] for nd in tetrahedra[k]]) for k in cells) / 6
    return [1 / vol if k in cells else Fraction(0) for k in range(len(tetrahedra))]


# ---------------------------------------------------------------------------------------------
# Finite elements over time (floats; not trusted)
# ---------------------------------------------------------------------------------------------


class _Steps:
    """Solves ``(mass / dt + theta stiff) x = b``, and keeps the factors for each ``dt``."""

    def __init__(self, stiff, mass, theta):
        self.stiff, self.mass, self.theta, self.kept = stiff, mass, theta, {}

    def solve(self, dt, b):
        if dt not in self.kept:
            rows = [{s: self.mass[r].get(s, 0.0) / dt + self.theta * self.stiff[r].get(s, 0.0)
                     for s in set(self.mass[r]) | set(self.stiff[r])}
                    for r in range(len(self.mass))]
            try:
                from scipy.sparse import csc_matrix
                from scipy.sparse.linalg import splu
            except ImportError:
                self.kept[dt] = lambda b: _solve_rows(rows, b)
            else:
                at = [(r, s, v) for r, row in enumerate(rows) for s, v in row.items()]
                A = csc_matrix(([v for _, _, v in at],
                                ([r for r, _, _ in at], [s for _, s, _ in at])), (len(b),) * 2)
                with _one_thread():
                    lu = splu(A)

                def solve(b):
                    from numpy import array
                    return [float(v) for v in lu.solve(array(b))]
                self.kept[dt] = solve
        return self.kept[dt](b)


def tet_heat_fem(*, nodes, tetrahedra, m, a, f, fixed, times, initial=None, initial_nodes=None,
                 inflow=None, exchange=None, factor=None, c=0, m_cells=None, a_cells=None,
                 c_cells=None, f_cells=None, theta=1):
    """Linear finite elements and the implicit Euler rule (``theta=1``; the trapezoidal rule is
    ``theta=0.5``). Returns, for each of ``times``, the value at each node (floats).

    ``initial`` is the state at time 0, or ``initial_nodes`` its values at the nodes. On the fixed
    faces the result has the fixed values from time 0 on. ``factor``, one number per time,
    multiplies ``f`` and ``inflow``."""
    n, many = len(tetrahedra), len(nodes)
    P = [tuple(read_fraction(v) for v in p) for p in nodes]
    held = {nd: float(v) for nd, v in _fixed_values(P, tetrahedra, fixed).items()}
    Mc, A, C, F = (_cells(v, t, n) for v, t in
                   ((m, m_cells), (a, a_cells), (c, c_cells), (f, f_cells)))
    K, B = [{} for _ in range(many)], [{} for _ in range(many)]
    const, scaled = [0.0] * many, [0.0] * many       # loads; the second follows `factor`
    for k, t in enumerate(tetrahedra):
        Q = [tuple(float(v) for v in P[nd]) for nd in t]
        J = _six_volumes(Q)
        grads = [tuple(-v / J for v in nn) for nn in _normals(Q)]
        for r in range(4):
            scaled[t[r]] += float(F[k]) * J / 24
            for s in range(4):
                mass = J / 120 * (2 if r == s else 1)
                B[t[r]][t[s]] = B[t[r]].get(t[s], 0.0) + float(Mc[k]) * mass
                K[t[r]][t[s]] = (K[t[r]].get(t[s], 0.0) + float(C[k]) * mass
                                 + float(A[k]) * J / 6 * _dot(grads[r], grads[s]))
    for (k, i), q in (inflow or {}).items():
        for j in _FACE[i]:
            scaled[tetrahedra[k][j]] += float(q) / 3
    for (k, i), (h, outside) in (exchange or {}).items():
        on = [tetrahedra[k][j] for j in _FACE[i]]
        for p in on:
            const[p] += float(h) * float(outside) / 3
            for q in on:
                K[p][q] = K[p].get(q, 0.0) + float(h) / 12 * (2 if p == q else 1)
    for nd in range(many):
        if not B[nd]:                                # in no tetrahedron
            B[nd] = {nd: 1.0}
    free = [nd for nd in range(many) if nd not in held]
    col = {nd: r for r, nd in enumerate(free)}
    steps = _Steps(*([{col[s]: v for s, v in M[nd].items() if s in col} for nd in free]
                     for M in (K, B)), float(theta))
    start = initial_nodes if initial_nodes is not None else [initial] * many
    u = [held.get(nd, float(v)) for nd, v in enumerate(start)]
    fac = [float(v) for v in factor] if factor is not None else [1.0] * len(times)
    out = [u]
    for i in range(1, len(times)):
        dt = float(times[i]) - float(times[i - 1])
        load = theta * fac[i] + (1 - theta) * fac[i - 1]
        # the fixed nodes do not change, so they only take part through K
        b = [const[nd] + load * scaled[nd]
             + sum(v * u[s] for s, v in B[nd].items() if s in col) / dt
             - (1 - theta) * sum(v * u[s] for s, v in K[nd].items() if s in col)
             - sum(v * u[s] for s, v in K[nd].items() if s not in col) for nd in free]
        x = steps.solve(dt, b) if free else []
        u = [held[nd] if nd in held else x[col[nd]] for nd in range(many)]
        out.append(u)
    return out


# ---------------------------------------------------------------------------------------------
# The certificate
# ---------------------------------------------------------------------------------------------


def _volume_miss(Q, J, a, flows, u, inner, points):
    """``Σ weight |σ - a grad u_h|² / a`` at the start, in the middle and at the end of a step:
    ``flows``, ``u`` and ``inner`` are pairs (start, end), ``inner`` the values at the corners of
    the divergence of the part of ``σ`` with no flow across the faces. With numbers, for one
    tetrahedron; with numpy arrays, for all of them."""
    N = _normals(Q)
    base = []
    for w, v in zip(flows, u):
        base.append([sum(v[i] * N[i][j] for i in range(4)) * a / J
                     - 2 / J * sum(w[i] * Q[i][j] for i in range(4)) for j in range(3)])
    total = [0.0, 0.0, 0.0]
    for lam, wt in points:
        ends = []
        for w, b, v in zip(flows, base, inner):
            s = 2 / J * (w[0] + w[1] + w[2] + w[3])
            t = [b[j] + s * sum(lm * q[j] for lm, q in zip(lam, Q)) for j in range(3)]
            for r in range(4):
                for o in range(r + 1, 4):
                    e = (v[r] - v[o]) / 4 * (lam[r] * lam[o])
                    t = [t[j] + e * (Q[o][j] - Q[r][j]) for j in range(3)]
            ends.append(t)
        mid = [(x + y) / 2 for x, y in zip(*ends)]
        for z, t in enumerate((ends[0], mid, ends[1])):
            total[z] = total[z] + wt * J / a * (t[0] * t[0] + t[1] * t[1] + t[2] * t[2])
    return total


class _Bound:
    """The bound of one step after the other (floats), as the checker adds it up."""

    def __init__(self, M, mass):
        self.M, self.mass, self.points = M, [float(v) for v in mass], _points()
        try:
            import numpy
        except ImportError:
            self.np = None
            return
        self.np = numpy
        self.Q = numpy.array(M.floats).transpose(1, 2, 0)            # corner, direction, cell
        self.J, self.A, self.C, self.m = (numpy.array([float(v) for v in x])
                                          for x in (M.J, M.A, M.C, mass))
        self.T = numpy.array(M.T).T

    def step(self, dt, u, flows, enter):
        """The integral over a step of the static bound; each argument is a pair (start, end)."""
        M, np = self.M, self.np
        if np is not None:
            v = [np.array([float(x) for x in y])[self.T] for y in u]
            rate = (v[1] - v[0]) / dt * self.m
            total = [float(x.sum()) for x in _volume_miss(
                self.Q, self.J, self.A, [np.array([[float(x) for x in r] for r in w]).T
                                         for w in flows], v, [self.C * x + rate for x in v],
                self.points)]
        else:
            total = [0.0, 0.0, 0.0]
            for k, t in enumerate(M.T):
                v = [[float(y[nd]) for nd in t] for y in u]
                c, r = float(M.C[k]), self.mass[k] / dt
                one = _volume_miss(M.floats[k], float(M.J[k]), float(M.A[k]),
                                   [[float(x) for x in w[k]] for w in flows], v,
                                   [[c * x + r * (e - s) for x, s, e in zip(y, *v)] for y in v],
                                   self.points)
                total = [x + y for x, y in zip(total, one)]
        for x, h in M.exchange.items():
            ends = [[float(w[x[0]][x[1]]) - g for g in M.entering(y, e, x)]
                    for w, y, e in zip(flows, u, enter)]
            mid = [(p + q) / 2 for p, q in zip(*ends)]
            for z, g in enumerate((ends[0], mid, ends[1])):
                total[z] += (sum(y * y for y in g) + sum(g) ** 2) / 12 / float(h)
        return dt / 6 * (total[0] + 4 * total[1] + total[2])


def tet_heat_certificate(*, nodes, tetrahedra, m, a, f, U, times, fixed, initial=None,
                         initial_nodes=None, inflow=None, exchange=None, factor=None, c=0,
                         m_cells=None, a_cells=None, c_cells=None, f_cells=None, goals=(),
                         tol=None, digits=9) -> dict:
    """A ``tet-heat-error`` certificate from ``U``: for each of ``times``, the values of a linear
    finite element solution at the nodes (``tet_heat_fem`` gives them, or any other solver). The
    other arguments are those of ``tet_heat_fem``.

    ``goals`` is a list of dicts with ``weight`` (one number per tetrahedron, see
    ``tet_average``) and ``first`` and ``last``, indices into ``times``: the range of
    ``Σ ∫ weight · u`` at every time of that period is added. Give ``lo`` or ``hi`` to claim these
    instead.

    Numbers are rounded to ``digits`` decimals; in units where the values are very small, use more.
    ``tol`` defaults to the bound found, rounded up."""
    def fr(v):
        return _grid(v, 10 ** digits)
    n, steps = len(tetrahedra), len(times) - 1
    if steps < 1 or len(U) != steps + 1:
        raise ValueError(f"need at least two times, and one row of U per time ({steps + 1}), "
                         f"got {len(U)}")
    if (initial is None) == (initial_nodes is None):
        raise ValueError("give either initial or initial_nodes")
    t = [read_fraction(v) for v in times]
    if t[0] != 0 or any(x >= y for x, y in zip(t, t[1:])):
        raise ValueError("times: must start at 0 and grow")
    inflow = {tuple(x): fr(q) for x, q in (inflow or {}).items()}
    exchange = {tuple(x): (read_fraction(h), read_fraction(v))
                for x, (h, v) in (exchange or {}).items()}
    # The mesh, the materials and the surface, checked and written as for the model without time.
    static = tet_error_certificate(nodes=nodes, tetrahedra=tetrahedra, a=a, f=f, U=U[0],
                                   fixed=fixed, inflow=inflow, exchange=exchange, c=c,
                                   a_cells=a_cells, c_cells=c_cells, f_cells=f_cells, tol=1,
                                   digits=digits)
    T = static["tetrahedra"]
    P = [tuple(read_fraction(v) for v in p) for p in static["nodes"]]
    Mc, A, C, F = ([fr(v) for v in _cells(v, tab, n)] for v, tab in
                   ((m, m_cells), (a, a_cells), (c, c_cells), (f, f_cells)))
    held = _fixed_values(P, T, static["fixed"])
    Uq = [[held.get(nd, fr(v)) for nd, v in enumerate(row)] for row in U]
    if any(len(row) != len(P) for row in Uq):
        raise ValueError(f"U: need one value per node ({len(P)}) at each time")
    fac = [fr(v) for v in factor] if factor is not None else [Fraction(1)] * (steps + 1)
    if len(fac) != steps + 1:
        raise ValueError(f"factor: need one number per time ({steps + 1}), got {len(fac)}")
    insulated = [tuple(x) for x in static.get("insulated", [])]
    enter = [_entering({x: y * q for x, q in inflow.items()}, exchange)[0] for y in fac]
    M = _Mesh(P, T, A, C, {tuple(x) for g in static["fixed"] for x in g["faces"]},
              set(insulated) | set(inflow), {x: h for x, (h, _) in exchange.items()})
    begin = ([fr(v) for v in initial_nodes] if initial_nodes is not None
             else [fr(initial)] * len(P))
    bound, zero, e = _Bound(M, Mc), [(0, 0, 0)] * n, [0.0]
    for k, tt in enumerate(T):                       # the error at time 0
        d = [float(begin[nd] - Uq[0][nd]) for nd in tt]
        e[0] += float(Mc[k] * M.J[k]) / 120 * (sum(v * v for v in d) + sum(d) ** 2)
    flow, flow_end = [], []
    for i in range(steps):
        dt = t[i + 1] - t[i]
        stored = [Mc[k] * M.J[k] / 24 * sum(Uq[i + 1][nd] - Uq[i][nd] for nd in tt) / dt
                  for k, tt in enumerate(T)]
        ends = []
        for x in (i, i + 1):
            load = [v + s for v, s in zip(M.load(Uq[x], [fac[x] * v for v in F]), stored)]
            ends.append(M.flows(Uq[x], load, enter[x], zero, digits))
        flow.append(ends[0])
        flow_end.append(ends[1])
        e.append(e[-1] + bound.step(float(dt), Uq[i:i + 2], ends, enter[i:i + 2]))
    if tol is None:
        tol = _bound(e[-1])

    def rows(A):
        return [[[_rat(v) for v in w] for w in W] for W in A]
    cert = {"kind": "tet-heat-error", **{k: v for k, v in static.items()
                                         if k not in ("kind", "u", "flow", "tol")},
            "m": _rat(Mc[0]), "times": [_rat(v) for v in t],
            "u": [[_rat(v) for v in row] for row in Uq],
            "flow": rows(flow), "flowEnd": rows(flow_end), "tol": _rat(read_fraction(tol))}
    if any(v != Mc[0] for v in Mc):
        cert["mCells"] = [_rat(v) for v in Mc]
    if initial_nodes is None:
        cert["initial"] = _rat(begin[0])
    else:
        cert["initialNodes"] = [_rat(v) for v in begin]
    if factor is not None:
        cert["factor"] = [_rat(v) for v in fac]
    if goals:
        cert["goals"] = [_goal(g, M, Mc, Uq, e, digits) for g in goals]
    return cert


def _goal(g, M, mass, U, e, digits):
    """One of the ``goals``, with the range that can be proved."""
    first, last = g["first"], g["last"]
    if not (0 <= first <= last and 1 <= last < len(U)) or len(g["weight"]) != M.n:
        raise ValueError("goals: need first <= last, last from 1 to the last index of times, and "
                         "one weight per tetrahedron")
    w = [_grid(v, 10 ** digits) for v in g["weight"]]
    gain = sum(float(x * x * M.J[k] / 6 / mass[k]) for k, x in enumerate(w) if x)

    def value(i):
        return float(sum(x * M.J[k] / 24 * sum(U[i][nd] for nd in M.T[k])
                         for k, x in enumerate(w) if x))
    low, up = [], []
    for i in range(min(first, last - 1), last):
        room = math.sqrt(gain * e[i + 1]) * (1 + _TOL_MARGIN)
        for x in ((i + 1,) if first == last else (i, i + 1)):
            low.append(value(x) - room)
            up.append(value(x) + room)
    unit = 10 ** digits
    lo = g.get("lo", Fraction(math.floor(min(low) * unit) - 1, unit))
    hi = g.get("hi", Fraction(math.ceil(max(up) * unit) + 1, unit))
    return {"weight": [_rat(v) for v in w], "first": first, "last": last,
            "lo": _rat(read_fraction(lo)), "hi": _rat(read_fraction(hi))}
