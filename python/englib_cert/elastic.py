"""Plane elasticity on a mesh of triangles, and the ``elastic-tri-error`` certificate.

The model: a plane body (plane stress or plane strain), small displacements, a linear material
``σ = C ε`` in Voigt's notation (strain ``(ε_xx, ε_yy, γ_xy)``, stress ``(σ_xx, σ_yy, σ_xy)``),
a load ``b`` per unit of area, and on each side on the edge either fixed parts of the
displacement (``u = g``) or a pressure and a shear. ``elastic_fem`` solves it with linear
elements (floats, not trusted). ``elastic_tri_error_certificate`` turns its answer into a
certificate: the displacement as exact polynomials and a balanced stress. The Lean checker then
proves a bound on the energy of the error (``Englib.Core.FiniteElement.ElasTri``).

The balanced stress comes from an Airy stress function ``φ``: ``σ_xx = ∂²φ/∂y²``,
``σ_yy = ∂²φ/∂x²``, ``σ_xy = -∂²φ/∂x∂y`` is symmetric and balances no load, and its traction
across a side is the derivative along the side of ``(∂φ/∂y, -∂φ/∂x)``. With ``φ`` a quintic on
each triangle, continuous with its slope across the sides (Argyris' element: at each corner the
value and the first and second derivatives, at the middle of each side the derivative across it),
the traction is the same seen from both triangles of every side, for any values of these numbers,
so they can be rounded to fractions and every check stays exact. The loads on the edge fix some of
them (solved exactly); the others are fitted by least squares to the stress of the finite element
solution. A load ``b`` that is the same polynomial everywhere adds the stress
``σ_xx = -∫ b_x dx``, ``σ_yy = -∫ b_y dy``.

A mesh is as in ``tri``: ``nodes`` ``(x, y)`` and ``triangles`` of three node indices,
counterclockwise; side ``i`` goes from corner ``i`` to corner ``(i + 1) % 3``. ``edges`` maps a
side ``(triangle, side)`` on the edge to ``{"fix": "x" | "y" | "xy", "pressure": p, "shear": s}``
(each part optional); a side on the edge that is not listed is free.
"""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _GAUSS4, _grid, _rat, read_fraction
from .tri import (_add, _barycentric, _ceil_digits, _degree, _diff, _floor_digits, _from_json,
                  _int_tri, _int_tri_f, _json, _jq, _lin, _mul, _nx, _on_side, _poly,
                  _quad_points, _scale, _solve, _value, tri_boundary)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "elastic_fem",
    "elastic_plane_strain",
    "elastic_plane_stress",
    "elastic_tri_error_certificate",
    "elastic_tri_lower",
    "elastic_tri_recovered",
]

# Monomials x^a y^b of degree at most 5, the space of Argyris' element.
_MONS = [(a, d - a) for d in range(6) for a in range(d, -1, -1)]

# The derivatives taken at each corner: value, d/dx, d/dy, d²/dx², d²/dxdy, d²/dy².
_CORNER = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]


def elastic_plane_stress(E, nu, thickness=1) -> list[list[Fraction]]:
    """The stiffness ``C`` of an isotropic material in plane stress (Hooke's law):
    ``t E / (1 - ν²) [[1, ν, 0], [ν, 1, 0], [0, 0, (1 - ν) / 2]]``, with the thickness ``t``
    included so that the energy is that of the plate. ``E`` is Young's modulus, ``ν`` Poisson's
    ratio (``-1 < ν < 1/2``)."""
    E, nu, t = Fraction(E), Fraction(nu), Fraction(thickness)
    k = t * E / (1 - nu * nu)
    return [[k, k * nu, Fraction(0)], [k * nu, k, Fraction(0)],
            [Fraction(0), Fraction(0), k * (1 - nu) / 2]]


def elastic_plane_strain(E, nu) -> list[list[Fraction]]:
    """The stiffness ``C`` of an isotropic material in plane strain (Hooke's law, per unit of
    thickness): ``E / ((1 + ν)(1 - 2ν)) [[1 - ν, ν, 0], [ν, 1 - ν, 0], [0, 0, (1 - 2ν) / 2]]``."""
    E, nu = Fraction(E), Fraction(nu)
    k = E / ((1 + nu) * (1 - 2 * nu))
    return [[k * (1 - nu), k * nu, Fraction(0)], [k * nu, k * (1 - nu), Fraction(0)],
            [Fraction(0), Fraction(0), k * (1 - 2 * nu) / 2]]


def _per_triangle(value, cells, n):
    if cells is not None:
        if len(cells) != n:
            raise ValueError(f"need {n} values, one per triangle, got {len(cells)}")
        return list(cells)
    return [value] * n


def _mat(C):
    return [[Fraction(v) for v in row] for row in C]


def _edges(triangles, edges):
    """Every side on the edge with its fixed parts and loads (free when not listed)."""
    edges = {tuple(s): v for s, v in (edges or {}).items()}
    bnd = set(tri_boundary(triangles))
    extra = set(edges) - bnd
    if extra:
        raise ValueError(f"not sides on the edge: {sorted(extra)}")
    out = {}
    for s in sorted(bnd):
        e = edges.get(s, {})
        fix = e.get("fix") or ""
        if fix not in ("", "x", "y", "xy"):
            raise ValueError(f"side {s}: fix must be 'x', 'y' or 'xy', got {fix!r}")
        out[s] = (fix, _poly(e.get("pressure")), _poly(e.get("shear")))
    return out


def _load_t(P, Q, pr, sh):
    """The load on the side from ``P`` to ``Q`` per unit of the side parameter ``t``, as two
    polynomials in ``t``: ``(-p ν₁ + s d₁, -p ν₂ + s d₂)`` with ``d = Q - P``,
    ``ν = (d₂, -d₁)`` (the checker's ``loadX``, ``loadY``)."""
    d = (Q[0] - P[0], Q[1] - P[1])
    p, s = _on_side(pr, P, Q), _on_side(sh, P, Q)
    lx = _add1(_scale1(-d[1], p), _scale1(d[0], s))
    ly = _add1(_scale1(d[0], p), _scale1(d[1], s))
    return lx, ly


def _add1(p, q, s=1):
    out = dict(p)
    for e, c in q.items():
        out[e] = out.get(e, 0) + s * c
    return {e: c for e, c in out.items() if c != 0}


def _scale1(s, p):
    return {e: s * c for e, c in p.items() if s * c != 0}


def _gauss01():
    return [((1 + x) / 2, w / 2) for x, w in _GAUSS4]


def elastic_fem(*, nodes, triangles, C, edges=None, b=(0, 0), g=(0, 0), C_cells=None):
    """Linear finite elements for plane elasticity: the displacement ``(u_x, u_y)`` at each
    node, in floats (not trusted). ``C`` is the stiffness (``elastic_plane_stress`` or
    ``elastic_plane_strain``), the same on every triangle unless ``C_cells`` gives one per
    triangle; ``b = (b_x, b_y)`` the load per unit of area; ``g = (g_x, g_y)`` the displacement
    where fixed; ``edges`` as in the module's description."""
    try:
        import numpy as np
    except ImportError:
        np = None
    n_t, n_n = len(triangles), len(nodes)
    Cs = [[[float(v) for v in row] for row in _mat(c)] for c in _per_triangle(C, C_cells, n_t)]
    bx, by = _poly(b[0]), _poly(b[1])
    gx, gy = _poly(g[0]), _poly(g[1])
    ed = _edges(triangles, edges)
    N = 2 * n_n
    K = [[0.0] * N for _ in range(N)] if np is None else np.zeros((N, N))
    F = [0.0] * N
    for k, t in enumerate(triangles):
        (x0, y0), (x1, y1), (x2, y2) = (tuple(map(float, nodes[v])) for v in t)
        J = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)
        if J <= 0:
            raise ValueError(f"triangle {k}: corners must go counterclockwise")
        dN = [((y1 - y2) / J, (x2 - x1) / J), ((y2 - y0) / J, (x0 - x2) / J),
              ((y0 - y1) / J, (x1 - x0) / J)]
        B = [[0.0] * 6 for _ in range(3)]
        for a in range(3):
            B[0][2 * a] = dN[a][0]
            B[1][2 * a + 1] = dN[a][1]
            B[2][2 * a] = dN[a][1]
            B[2][2 * a + 1] = dN[a][0]
        Ck = Cs[k]
        CB = [[sum(Ck[r][s] * B[s][c] for s in range(3)) for c in range(6)] for r in range(3)]
        dofs = [2 * t[a] + j for a in range(3) for j in range(2)]
        for r in range(6):
            for c in range(6):
                K[dofs[r]][dofs[c]] += J / 2 * sum(B[s][r] * CB[s][c] for s in range(3))
        # The load per unit of area, with the points of the triangle.
        for x, y, w in _quad_points(*[tuple(map(Fraction, nodes[v])) for v in t]):
            lam = [((x1 - x) * (y2 - y) - (x2 - x) * (y1 - y)) / J,
                   ((x2 - x) * (y0 - y) - (x0 - x) * (y2 - y)) / J,
                   ((x0 - x) * (y1 - y) - (x1 - x) * (y0 - y)) / J]
            fbx = float(_value(bx, Fraction(x), Fraction(y))) if bx else 0.0
            fby = float(_value(by, Fraction(x), Fraction(y))) if by else 0.0
            for a in range(3):
                F[2 * t[a]] += w * lam[a] * fbx
                F[2 * t[a] + 1] += w * lam[a] * fby
    fixed = {}
    for (k, i), (fix, pr, sh) in ed.items():
        a, c = triangles[k][i], triangles[k][_nx(i)]
        P = tuple(map(Fraction, nodes[a]))
        Q = tuple(map(Fraction, nodes[c]))
        lx, ly = _load_t(P, Q, pr, sh)
        for t_, w in _gauss01():
            vx = sum(float(cf) * t_ ** m for m, cf in lx.items())
            vy = sum(float(cf) * t_ ** m for m, cf in ly.items())
            if "x" not in fix:
                F[2 * a] += w * (1 - t_) * vx
                F[2 * c] += w * t_ * vx
            if "y" not in fix:
                F[2 * a + 1] += w * (1 - t_) * vy
                F[2 * c + 1] += w * t_ * vy
        for v in (a, c):
            X, Y = map(Fraction, nodes[v])
            if "x" in fix:
                fixed[2 * v] = float(_value(gx, X, Y))
            if "y" in fix:
                fixed[2 * v + 1] = float(_value(gy, X, Y))
    free = [d for d in range(N) if d not in fixed]
    if np is not None:
        fx = sorted(fixed)
        rhs = np.array(F)[free] - K[np.ix_(free, fx)] @ np.array([fixed[d] for d in fx])
        sol = np.linalg.solve(K[np.ix_(free, free)], rhs)
    else:
        rhs = [F[d] - sum(K[d][f] * v for f, v in fixed.items()) for d in free]
        sol = _solve([[K[r][c] for c in free] for r in free], rhs)
    U = [0.0] * N
    for d, v in fixed.items():
        U[d] = v
    for d, v in zip(free, sol):
        U[d] = float(v)
    return [(U[2 * v], U[2 * v + 1]) for v in range(n_n)]


def _anti(p, ax):
    """An antiderivative along ``x`` (``ax = 0``) or ``y`` (``ax = 1``)."""
    out = {}
    for (i, j), c in p.items():
        e = (i + 1, j) if ax == 0 else (i, j + 1)
        out[e] = c / (e[ax])
    return out


def _dmono(a, b, p, q, x, y):
    """``∂^{p+q}/∂x^p ∂y^q`` of ``x^a y^b`` at ``(x, y)``."""
    if p > a or q > b:
        return 0
    ca = math.perm(a, p)
    cb = math.perm(b, q)
    return ca * cb * x ** (a - p) * y ** (b - q)


def _solve_frac(A, B):
    """``A X = B`` exactly for a square invertible ``A`` and a list of right-hand columns
    ``B`` (each a list)."""
    n = len(A)
    m = len(B)
    M = [list(A[r]) + [B[c][r] for c in range(m)] for r in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        inv = 1 / M[col][col]
        M[col] = [v * inv for v in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f * b for a, b in zip(M[r], M[col])]
    return [[M[r][n + c] for r in range(n)] for c in range(m)]


def elastic_tri_error_certificate(*, nodes, triangles, C, U, edges=None, b=(0, 0), g=(0, 0),
                                  C_cells=None, tol=None, digits=12) -> dict:
    """An ``elastic-tri-error`` certificate for plane elasticity on the mesh, with the linear
    finite element displacement ``U`` (``elastic_fem`` gives it, one ``(u_x, u_y)`` per node).

    The balanced stress comes from an Airy stress function of Argyris' element (see the module's
    description), so it is a cubic on each triangle. Its limits: ``b`` must be the same
    polynomial on every triangle, of degree at most 2; the pressures and shears of degree at most
    3; ``g`` of degree at most 1; and at a corner between two loaded sides the loads must allow a
    continuous stress there (else a ``ValueError`` names the corner).

    ``tol`` defaults to the bound found, rounded up. The checker proves that the energy of the
    error, ``Σ ∫ ε(u - u_h) · C ε(u - u_h)``, is at most ``tol²`` for every true displacement
    ``u``."""
    try:
        import numpy as np
    except ImportError as e:
        raise ImportError("elastic_tri_error_certificate needs numpy") from e

    def fr(v):
        return _grid(v, 10 ** digits)
    n_t, n_n = len(triangles), len(nodes)
    P = [(Fraction(x), Fraction(y)) for x, y in nodes]
    Cs = [_mat(c) for c in _per_triangle(C, C_cells, n_t)]
    bx, by = _poly(b[0]), _poly(b[1])
    gx, gy = _poly(g[0]), _poly(g[1])
    if _degree(bx) > 2 or _degree(by) > 2:
        raise ValueError("b: this producer needs a load of degree at most 2")
    if _degree(gx) > 1 or _degree(gy) > 1:
        raise ValueError("g: this producer needs a displacement of degree at most 1 where fixed")
    ed = _edges(triangles, edges)
    for s, (fix, pr, sh) in ed.items():
        if _degree(pr) > 3 or _degree(sh) > 3:
            raise ValueError(f"side {s}: this producer needs loads of degree at most 3")
    corner = [[P[v] for v in t] for t in triangles]
    for k in range(n_t):
        if _jq(*corner[k]) <= 0:
            raise ValueError(f"triangle {k}: corners must go counterclockwise")
    # The finite element displacement, exactly; held to g where fixed.
    Ux = [fr(float(u[0])) for u in U]
    Uy = [fr(float(u[1])) for u in U]
    for (k, i), (fix, _, _) in ed.items():
        for v in (triangles[k][i], triangles[k][_nx(i)]):
            if "x" in fix:
                Ux[v] = _value(gx, *P[v])
            if "y" in fix:
                Uy[v] = _value(gy, *P[v])

    def p1(vals, k):
        (x0, y0), (x1, y1), (x2, y2) = corner[k]
        u0, u1, u2 = (vals[v] for v in triangles[k])
        J = _jq(*corner[k])
        cx = ((u1 - u0) * (y2 - y0) - (u2 - u0) * (y1 - y0)) / J
        cy = ((u2 - u0) * (x1 - x0) - (u1 - u0) * (x2 - x0)) / J
        return _lin(u0 - cx * x0 - cy * y0, cx, cy)
    ux = [p1(Ux, k) for k in range(n_t)]
    uy = [p1(Uy, k) for k in range(n_t)]
    # The stress of the finite element solution (constant on each triangle).
    ceps = []
    for k in range(n_t):
        e = [_value(_diff(ux[k], 0), 0, 0), _value(_diff(uy[k], 1), 0, 0),
             _value(_diff(ux[k], 1), 0, 0) + _value(_diff(uy[k], 0), 0, 0)]
        ceps.append([sum(Cs[k][r][c] * e[c] for c in range(3)) for r in range(3)])
    # The stress that carries b: σ_xx = -∫ b_x dx, σ_yy = -∫ b_y dy.
    spx, spy = _scale(-1, _anti(bx, 0)), _scale(-1, _anti(by, 1))
    # Degrees of freedom of φ: six per node, one per side (the derivative across it, at its
    # middle, along ν of the side oriented from its lower node to its higher).
    side_of = {}
    for k, t in enumerate(triangles):
        for i in range(3):
            key = tuple(sorted((t[i], t[_nx(i)])))
            side_of.setdefault(key, len(side_of))
    n_dof = 6 * n_n + len(side_of)

    def local(k):
        t = triangles[k]
        return ([6 * v + r for v in t for r in range(6)] +
                [6 * n_n + side_of[tuple(sorted((t[i], t[_nx(i)])))] for i in range(3)])

    def functionals(k):
        """The 21 functionals of triangle k applied to the monomials: rows, exactly."""
        t = triangles[k]
        rows = []
        for v in t:
            X, Y = P[v]
            for p, q in _CORNER:
                rows.append([Fraction(_dmono(a, bb, p, q, X, Y)) for a, bb in _MONS])
        for i in range(3):
            a0, a1 = sorted((t[i], t[_nx(i)]))
            Pa, Pb = P[a0], P[a1]
            nu = (Pb[1] - Pa[1], -(Pb[0] - Pa[0]))
            X, Y = (Pa[0] + Pb[0]) / 2, (Pa[1] + Pb[1]) / 2
            rows.append([nu[0] * _dmono(a, bb, 1, 0, X, Y) + nu[1] * _dmono(a, bb, 0, 1, X, Y)
                         for a, bb in _MONS])
        return rows
    # Float inverses for the fit; exact ones for the triangles along loaded sides.
    Vinv_f = []
    for k in range(n_t):
        V = np.array([[float(v) for v in row] for row in functionals(k)])
        Vinv_f.append(np.linalg.inv(V))
    exact_inv = {}

    def vinv(k):
        if k not in exact_inv:
            V = functionals(k)
            cols = _solve_frac(V, [[Fraction(int(r == c)) for r in range(21)]
                                   for c in range(21)])
            exact_inv[k] = [[cols[c][r] for c in range(21)] for r in range(21)]
        return exact_inv[k]
    # Constraints: on a loaded side, d/dt (φ_y, -φ_x) along it is the load minus the traction of
    # the stress that carries b, part by part where not fixed.
    rows, rhs, where = [], [], []
    for (k, i), (fix, pr, sh) in sorted(ed.items()):
        if fix == "xy":
            continue
        Pa, Pb = corner[k][i], corner[k][_nx(i)]
        d = (Pb[0] - Pa[0], Pb[1] - Pa[1])
        lx, ly = _load_t(Pa, Pb, pr, sh)
        # The traction of the stress that carries b: flux(sxx, sxy) = sxx ν₁ (σ_xy = 0).
        tpx = _scale1(d[1], _on_side(spx, Pa, Pb))
        tpy = _scale1(-d[0], _on_side(spy, Pa, Pb))
        Vi = vinv(k)
        loc = local(k)
        for comp, (load, tp, (dp, dq), sign) in enumerate(
                [(lx, tpx, (0, 1), 1), (ly, tpy, (1, 0), -1)]):
            if "xy"[comp] in fix:
                continue
            target = _add1(load, tp, -1)
            # ∫_0^t target: the change of sign · ∂φ/∂(y or x) along the side.
            integ = {m + 1: c / (m + 1) for m, c in target.items()}
            # sign · ∂φ along the side as a polynomial in t, per local dof.
            per_dof = []
            for j in range(21):
                poly = {}
                for mi, (a, bb) in enumerate(_MONS):
                    c = Vi[mi][j]
                    if c == 0 or a < dp or bb < dq:
                        continue
                    term = {(a - dp, bb - dq): c * math.perm(a, dp) * math.perm(bb, dq)}
                    poly = _add(poly, term)
                per_dof.append(_on_side(poly, Pa, Pb))
            for m in range(1, 6):
                row = {}
                for j in range(21):
                    c = sign * per_dof[j].get(m, 0)
                    if c != 0:
                        row[loc[j]] = row.get(loc[j], 0) + c
                rows.append(row)
                rhs.append(integ.get(m, Fraction(0)))
                where.append((k, i))
    # Exact reduced row echelon form of the constraints (sparse rows).
    piv_rows = []               # (pivot column, row dict with 1 at the pivot, rhs)
    for row, r, side in zip(rows, rhs, where):
        row = dict(row)
        for pc, prow, pr_ in piv_rows:
            c = row.get(pc, 0)
            if c:
                for col, v in prow.items():
                    row[col] = row.get(col, 0) - c * v
                r -= c * pr_
                row = {col: v for col, v in row.items() if v != 0}
        if not row:
            if r != 0:
                raise ValueError(f"side {side}: the loads on the edge do not allow a continuous "
                                 "balanced stress (at a corner of this side the loads, or the "
                                 "sides without shear, ask for two different stresses there; "
                                 "or the loads do not balance)")
            continue
        pc = min(row)
        inv = 1 / row[pc]
        row = {col: v * inv for col, v in row.items()}
        r *= inv
        new = []
        for qc, qrow, qr in piv_rows:
            c = qrow.get(pc, 0)
            if c:
                for col, v in row.items():
                    qrow[col] = qrow.get(col, 0) - c * v
                qr -= c * r
                qrow = {col: v for col, v in qrow.items() if v != 0}
            new.append((qc, qrow, qr))
        piv_rows = new + [(pc, row, r)]
    pivots = {pc: (row, r) for pc, row, r in piv_rows}
    free = [j for j in range(n_dof) if j not in pivots]
    fidx = {j: n for n, j in enumerate(free)}
    # d = d0 + N d_free.
    Nm = np.zeros((n_dof, len(free)))
    d0 = np.zeros(n_dof)
    for j in free:
        Nm[j, fidx[j]] = 1.0
    for pc, (row, r) in pivots.items():
        d0[pc] = float(r)
        for col, v in row.items():
            if col != pc:
                Nm[pc, fidx[col]] -= float(v)
    # The fit: Σ ∫ (σ(φ) + σ_b - C ε(u_h)) · S (…) over the triangles.
    Mg = np.zeros((n_dof, n_dof))
    rg = np.zeros(n_dof)
    for k in range(n_t):
        S = np.linalg.inv(np.array([[float(v) for v in row] for row in Cs[k]]))
        loc = local(k)
        Gk = np.zeros((21, 21))
        rk = np.zeros(21)
        for x, y, w in _quad_points(*corner[k]):
            D2 = np.array([[_dmono(a, bb, 0, 2, x, y) for a, bb in _MONS],
                           [_dmono(a, bb, 2, 0, x, y) for a, bb in _MONS],
                           [-_dmono(a, bb, 1, 1, x, y) for a, bb in _MONS]])
            B = D2 @ Vinv_f[k]
            Xf, Yf = Fraction(x), Fraction(y)
            sp = np.array([float(_value(spx, Xf, Yf)) if spx else 0.0,
                           float(_value(spy, Xf, Yf)) if spy else 0.0, 0.0])
            tgt = np.array([float(v) for v in ceps[k]]) - sp
            Gk += w * B.T @ S @ B
            rk += w * B.T @ S @ tgt
        Mg[np.ix_(loc, loc)] += Gk
        rg[loc] += rk
    Mr = Nm.T @ Mg @ Nm
    rr = Nm.T @ (rg - Mg @ d0)
    scale = max(float(np.max(np.abs(np.diag(Mr)))), 1e-300)
    Mr += 1e-12 * scale * np.eye(len(free))
    sol = np.linalg.solve(Mr, rr)
    # Round the free numbers, then the fixed ones exactly.
    dq = [Fraction(0)] * n_dof
    for j in free:
        dq[j] = fr(float(sol[fidx[j]]))
    for pc, (row, r) in pivots.items():
        dq[pc] = r - sum(v * dq[col] for col, v in row.items() if col != pc)
    # The stress on each triangle, exactly.
    sxx, syy, sxy = [], [], []
    for k in range(n_t):
        loc = local(k)
        dl = [dq[j] for j in loc]
        if k in exact_inv:
            Vi = exact_inv[k]
            coef = [sum(Vi[r][c] * dl[c] for c in range(21)) for r in range(21)]
        else:
            coef = _solve_frac(functionals(k), [dl])[0]
        phi = {e: c for e, c in zip(_MONS, coef) if c != 0}
        sxx.append(_add(_diff(_diff(phi, 1), 1), spx))
        syy.append(_add(_diff(_diff(phi, 0), 0), spy))
        sxy.append(_scale(-1, _diff(_diff(phi, 0), 1)))
    if tol is None:
        eta2 = 0.0
        for k in range(n_t):
            S = np.linalg.inv(np.array([[float(v) for v in row] for row in Cs[k]]))
            for x, y, w in _quad_points(*corner[k]):
                Xf, Yf = Fraction(x), Fraction(y)
                tau = np.array([float(_value(s[k], Xf, Yf)) for s in (sxx, syy, sxy)]) - \
                    np.array([float(v) for v in ceps[k]])
                eta2 += w * float(tau @ S @ tau)
        tol = Fraction(math.sqrt(eta2) * (1 + 1e-6) + 1e-12).limit_denominator(10 ** 12)
    cert = {"kind": "elastic-tri-error",
            "nodes": [[_rat(x), _rat(y)] for x, y in P],
            "triangles": [list(t) for t in triangles],
            "ux": [_json(p) for p in ux],
            "uy": [_json(p) for p in uy],
            "sxx": [_json(p) for p in sxx],
            "syy": [_json(p) for p in syy],
            "sxy": [_json(p) for p in sxy],
            "edges": [], "tol": _rat(Fraction(tol))}
    if all(c == Cs[0] for c in Cs):
        cert["C"] = [[_rat(v) for v in row] for row in Cs[0]]
    else:
        cert["CCells"] = [[[_rat(v) for v in row] for row in c] for c in Cs]
    if bx or by:
        cert["b"] = [_json(bx), _json(by)]
    if gx or gy:
        cert["g"] = [_json(gx), _json(gy)]
    for (k, i), (fix, pr, sh) in sorted(ed.items()):
        e = {"side": [k, i]}
        if fix:
            e["fix"] = fix
        if pr:
            e["pressure"] = _json(pr)
        if sh:
            e["shear"] = _json(sh)
        cert["edges"].append(e)
    return cert


# ---------------------------------------------------------------------------------------------
# Lower bound and effectivity of a recovered stress estimate


def _cert_elastic(cert):
    """The data of an ``elastic-tri-error`` certificate, exactly: corners, stiffness and load of
    each triangle, the displacement, and the sides on the edge with ``(fix, pressure, shear)``."""
    P = [(read_fraction(x), read_fraction(y)) for x, y in cert["nodes"]]
    tris = cert["triangles"]
    n = len(tris)
    corner = [[P[v] for v in t] for t in tris]
    if "CCells" in cert:
        Cs = [[[read_fraction(v) for v in row] for row in c] for c in cert["CCells"]]
    else:
        C = [[read_fraction(v) for v in row] for row in cert["C"]]
        Cs = [C] * n
    if "bCells" in cert:
        bs = [(_from_json(b[0]), _from_json(b[1])) for b in cert["bCells"]]
    elif "b" in cert:
        bs = [(_from_json(cert["b"][0]), _from_json(cert["b"][1]))] * n
    else:
        bs = [({}, {})] * n
    ux = [_from_json(p) for p in cert["ux"]]
    uy = [_from_json(p) for p in cert["uy"]]
    edge = {}
    for e in cert["edges"]:
        edge[tuple(e["side"])] = (e.get("fix") or "", _from_json(e.get("pressure")),
                                  _from_json(e.get("shear")))
    return P, tris, corner, Cs, bs, ux, uy, edge


def _strain(px, py):
    """The strain (Voigt's notation) of the displacement ``(px, py)``, three polynomials."""
    return [_diff(px, 0), _diff(py, 1), _add(_diff(px, 1), _diff(py, 0))]


def _cstrain(C, e):
    return [_add(_add(_scale(C[r][0], e[0]), _scale(C[r][1], e[1])), _scale(C[r][2], e[2]))
            for r in range(3)]


def _dot3(a, b):
    return _add(_add(_mul(a[0], b[0]), _mul(a[1], b[1])), _mul(a[2], b[2]))


def _int01(p):
    """The exact integral over ``[0, 1]`` of a polynomial ``{power of t: coefficient}``."""
    return sum((c / (m + 1) for m, c in p.items()), Fraction(0))


def _mul1(p, q):
    out = {}
    for a, c in p.items():
        for b, d in q.items():
            out[a + b] = out.get(a + b, 0) + c * d
    return {e: c for e, c in out.items() if c != 0}


def _lower_rn(data, w1, w2):
    """The checker's ``r`` and ``N`` for the test displacement ``(w1, w2)``, exactly."""
    P, tris, corner, Cs, bs, ux, uy, edge = data
    r = N = Fraction(0)
    for k, Q in enumerate(corner):
        ew = _strain(w1[k], w2[k])
        ch = _cstrain(Cs[k], _strain(ux[k], uy[k]))
        res = _add(_add(_mul(bs[k][0], w1[k]), _mul(bs[k][1], w2[k])), _dot3(ch, ew), -1)
        r += _int_tri(res, *Q)
        N += _int_tri(_dot3(_cstrain(Cs[k], ew), ew), *Q)
        for i in range(3):
            if (k, i) not in edge:
                continue
            fix, pr, sh = edge[(k, i)]
            A, B = Q[i], Q[_nx(i)]
            lx, ly = _load_t(A, B, pr, sh)
            if "x" not in fix:
                r += _int01(_mul1(lx, _on_side(w1[k], A, B)))
            if "y" not in fix:
                r += _int01(_mul1(ly, _on_side(w2[k], A, B)))
    return r, N


def elastic_tri_lower(cert, *, digits=12, margin=1e-6) -> dict:
    """Add a proved **lower** bound on the error to an ``elastic-tri-error`` certificate
    (``lower``).

    The test displacement ``w`` approximates the error ``u - u_h`` in a richer space: for each
    part (``x`` and ``y``), one quadratic bubble on each side where that part is not fixed
    (``4 λ_i λ_j``, shared by the two triangles of a side) and one cubic bubble in each triangle
    (``27 λ_0 λ_1 λ_2``). Its coefficients solve, in floats, the equations of the model for the
    error on these bubbles (a hierarchical error estimate). The checker computes, exactly,
    ``r = Σ ∫ (b · w - C ε(u_h) · ε(w))`` plus the work of the loads on the edge, and
    ``N = Σ ∫ ε(w) · C ε(w)``, and proves that the energy of the error of every true displacement
    is at least ``r² / N``. ``lo`` is the square root of that, rounded down with a relative
    ``margin``. Needs numpy. Returns a new certificate."""
    try:
        import numpy as np
    except ImportError as e:
        raise ImportError("elastic_tri_lower needs numpy") from e
    data = _cert_elastic(cert)
    P, tris, corner, Cs, bs, ux, uy, edge = data
    n_t = len(tris)
    by_nodes = {(t[i], t[_nx(i)]): (k, i) for k, t in enumerate(tris) for i in range(3)}
    # Degrees of freedom: (side, part) where the part is free, shared sides once; then
    # (triangle, part) for the inner bubbles.
    dof = {}
    n_dof = 0
    for k, t in enumerate(tris):
        for i in range(3):
            fix = edge[(k, i)][0] if (k, i) in edge else ""
            for c, ax in enumerate("xy"):
                if ax in fix or (k, i, c) in dof:
                    continue
                dof[(k, i, c)] = n_dof
                other = by_nodes.get((t[_nx(i)], t[i]))
                if other is not None:
                    dof[(other[0], other[1], c)] = n_dof
                n_dof += 1
    inner = {(k, c): n_dof + 2 * k + c for k in range(n_t) for c in range(2)}
    n_dof += 2 * n_t
    basis = []
    for k in range(n_t):
        Q = corner[k]
        lam = [_barycentric(Q, j) for j in range(3)]
        loc = [(dof[(k, i, c)], c, _scale(4, _mul(lam[i], lam[_nx(i)])))
               for i in range(3) for c in range(2) if (k, i, c) in dof]
        cub = _scale(27, _mul(_mul(lam[0], lam[1]), lam[2]))
        loc += [(inner[(k, c)], c, cub) for c in range(2)]
        basis.append(loc)
    K = np.zeros((n_dof, n_dof))
    rhs = np.zeros(n_dof)
    for k in range(n_t):
        Q = corner[k]
        pts = _quad_points(*Q)
        ch = _cstrain(Cs[k], _strain(ux[k], uy[k]))
        strains = [_strain(bf, {}) if c == 0 else _strain({}, bf) for _, c, bf in basis[k]]
        for r_, (dr, cr, br) in enumerate(basis[k]):
            res = _add(_mul(bs[k][cr], br), _dot3(ch, strains[r_]), -1)
            rhs[dr] += _int_tri_f(res, pts)
            cs_r = _cstrain(Cs[k], strains[r_])
            for s_, (ds, _, _) in enumerate(basis[k]):
                K[dr, ds] += _int_tri_f(_dot3(cs_r, strains[s_]), pts)
        for i in range(3):
            if (k, i) not in edge:
                continue
            fix, pr, sh = edge[(k, i)]
            A, B = Q[i], Q[_nx(i)]
            lx, ly = _load_t(A, B, pr, sh)
            for dr, cr, br in basis[k]:
                if "xy"[cr] in fix:
                    continue
                rhs[dr] += float(_int01(_mul1(lx if cr == 0 else ly, _on_side(br, A, B))))
    coef = np.linalg.solve(K, rhs)
    cq = [_grid(float(v), 10 ** digits) for v in coef]
    w1, w2 = [], []
    for k in range(n_t):
        px, py = {}, {}
        for d, c, bf in basis[k]:
            if c == 0:
                px = _add(px, _scale(cq[d], bf))
            else:
                py = _add(py, _scale(cq[d], bf))
        w1.append(px)
        w2.append(py)
    r, N = _lower_rn(data, w1, w2)
    if r <= 0 or N <= 0:
        raise ValueError("the bubbles find no error to bound from below (r ≤ 0)")
    lo = _floor_digits(math.sqrt(float(r * r / N)) * (1 - margin), digits)
    out = dict(cert)
    out["lower"] = {"wx": [_json(p) for p in w1], "wy": [_json(p) for p in w2], "lo": _rat(lo)}
    return out


def _inv3(C):
    """The inverse of a 3 × 3 matrix of fractions (by the adjugate)."""
    a = C
    det = (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1])
           - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
           + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]))
    adj = [[a[1][1] * a[2][2] - a[1][2] * a[2][1], a[0][2] * a[2][1] - a[0][1] * a[2][2],
            a[0][1] * a[1][2] - a[0][2] * a[1][1]],
           [a[1][2] * a[2][0] - a[1][0] * a[2][2], a[0][0] * a[2][2] - a[0][2] * a[2][0],
            a[0][2] * a[1][0] - a[0][0] * a[1][2]],
           [a[1][0] * a[2][1] - a[1][1] * a[2][0], a[0][1] * a[2][0] - a[0][0] * a[2][1],
            a[0][0] * a[1][1] - a[0][1] * a[1][0]]]
    return [[v / det for v in row] for row in adj]


def _recover_nodal(P, tris, corner, vals, method):
    """Values at the nodes of a field given by one constant per triangle (``vals[k]``, a tuple):
    by superconvergent patch recovery (``"spr"``: a least squares plane through the values at
    the centroids of the triangles around the node) or by their average weighted by area."""
    cen = [(sum(float(q[0]) for q in Q) / 3, sum(float(q[1]) for q in Q) / 3) for Q in corner]
    area = [float(_jq(*Q)) / 2 for Q in corner]
    patch = {}
    for k, t in enumerate(tris):
        for nd in t:
            patch.setdefault(nd, []).append(k)
    m = len(vals[0])
    nodal = {}
    for nd, ks in patch.items():
        nodal[nd] = tuple(sum(area[k] * vals[k][d] for k in ks) / sum(area[k] for k in ks)
                          for d in range(m))
        if method == "average" or len(ks) < 3:
            continue
        xs = [cen[k][0] for k in ks]
        ys = [cen[k][1] for k in ks]
        x0, x1, y0, y1 = min(xs), max(xs), min(ys), max(ys)
        if x1 <= x0 or y1 <= y0:
            continue
        rows = [(1.0, -1 + 2 * (cen[k][0] - x0) / (x1 - x0),
                 -1 + 2 * (cen[k][1] - y0) / (y1 - y0)) for k in ks]
        M = [[sum(r[i] * r[j] for r in rows) for j in range(3)] for i in range(3)]
        det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
               - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
               + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
        if abs(det) < 1e-9 * max(1.0, abs(M[0][0])) ** 3:
            continue
        xi = -1 + 2 * (float(P[nd][0]) - x0) / (x1 - x0)
        eta = -1 + 2 * (float(P[nd][1]) - y0) / (y1 - y0)
        val = []
        for d in range(m):
            b = [sum(r[i] * vals[k][d] for r, k in zip(rows, ks)) for i in range(3)]
            c = _solve([row[:] for row in M], b)
            val.append(c[0] + c[1] * xi + c[2] * eta)
        nodal[nd] = tuple(val)
    return nodal


def elastic_tri_recovered(cert, *, method="spr", digits=12, margin=1e-6) -> dict:
    """Add a recovered stress and a proved range for the effectivity index of its estimate
    (``recovered``) to an ``elastic-tri-error`` certificate that has a ``lower`` bound
    (``elastic_tri_lower``).

    The recovered stress ``σ*`` is continuous and linear on each triangle, with its values at the
    corners taken from the stress ``C ε(u_h)`` around each corner, by superconvergent patch
    recovery (``method="spr"``) or by an average weighted by area (``"average"``). Its estimate
    ``η*² = Σ ∫ (σ* - C ε(u_h)) · S (σ* - C ε(u_h))`` (``S`` the compliance) is what a
    Zienkiewicz–Zhu error estimator of a structural program reports; it is not a bound. With the
    proved ``lo² ≤ E ≤ tol²``, the effectivity index ``η* / √E`` lies in
    ``[η* / tol, η* / lo]``, which the checker proves. The ends are rounded outwards with a
    relative ``margin``. Returns a new certificate."""
    if "lower" not in cert:
        raise ValueError("the certificate needs a lower bound first (elastic_tri_lower)")
    if method not in ("spr", "average"):
        raise ValueError(f"unknown method {method!r}: use 'spr' or 'average'")
    data = _cert_elastic(cert)
    P, tris, corner, Cs, bs, ux, uy, edge = data
    n_t = len(tris)
    ch = [_cstrain(Cs[k], _strain(ux[k], uy[k])) for k in range(n_t)]
    cen = [(sum(q[0] for q in Q) / 3, sum(q[1] for q in Q) / 3) for Q in corner]
    vals = [tuple(float(_value(ch[k][d], *cen[k])) for d in range(3)) for k in range(n_t)]
    nodal = _recover_nodal(P, tris, corner, vals, method)
    nodal = {nd: tuple(_grid(v, 10 ** digits) for v in vs) for nd, vs in nodal.items()}
    rec = [[], [], []]
    est = Fraction(0)
    for k, t in enumerate(tris):
        Q = corner[k]
        lam = [_barycentric(Q, j) for j in range(3)]
        sk = []
        for d in range(3):
            p = {}
            for j, nd in enumerate(t):
                p = _add(p, _scale(nodal[nd][d], lam[j]))
            rec[d].append(p)
            sk.append(p)
        tau = [_add(sk[d], ch[k][d], -1) for d in range(3)]
        S = _inv3(Cs[k])
        stau = [_add(_add(_scale(S[r][0], tau[0]), _scale(S[r][1], tau[1])),
                     _scale(S[r][2], tau[2])) for r in range(3)]
        est += _int_tri(_dot3(tau, stau), *Q)
    tol = read_fraction(cert["tol"])
    lo = read_fraction(cert["lower"]["lo"])
    eta = math.sqrt(float(est))
    t_lo = _floor_digits(eta / float(tol) * (1 - margin), 6)
    t_hi = _ceil_digits(eta / float(lo) * (1 + margin), 6)
    out = dict(cert)
    out["recovered"] = {"sxx": [_json(p) for p in rec[0]], "syy": [_json(p) for p in rec[1]],
                        "sxy": [_json(p) for p in rec[2]], "effectivity": [_rat(t_lo), _rat(t_hi)]}
    return out
