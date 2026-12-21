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

from ._common import _GAUSS4, _grid, _rat
from .tri import (_add, _degree, _diff, _json, _jq, _lin, _nx, _on_side, _poly, _quad_points,
                  _scale, _solve, _value, tri_boundary)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "elastic_fem",
    "elastic_plane_strain",
    "elastic_plane_stress",
    "elastic_tri_error_certificate",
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
