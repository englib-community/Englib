"""Finite elements on a mesh of triangles, and the ``tri-error`` certificate.

The model: ``-div (a grad u) + c u = f`` on a region made of triangles; each side on the edge of
the region is either fixed (``u = g``) or insulated (nothing flows across it). ``tri_fem`` solves
it with linear elements (floats, not trusted). ``tri_error_certificate`` turns its answer into a
certificate: the solution as exact polynomials, and a balanced flux. The Lean checker then proves
a bound on the energy of the error (``Englib.Core.FiniteElement.Tri``).

A polynomial is kept here as a dict ``{(i, j): coefficient}`` for ``x^i y^j``. In JSON it is a
list of rows: row ``i`` holds the coefficients of ``x^i y^0, x^i y^1, ...``.

A mesh is a list of ``nodes`` ``(x, y)`` and a list of ``triangles``: three node indices,
counterclockwise. Side ``i`` of a triangle goes from its corner ``i`` to corner ``(i + 1) % 3``.
"""

from __future__ import annotations

import math
from contextlib import nullcontext
from fractions import Fraction

from ._common import read_fraction, _GAUSS4, _grid, _rat
from ._common import _solve as _solve_py

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "tri_boundary",
    "tri_error_certificate",
    "tri_fem",
    "tri_goal",
    "tri_grid",
    "tri_lower",
    "tri_recovered",
]


def _solve(A, b):
    """Solve a dense linear system in floats: with numpy if it is installed (much faster on large
    meshes), else in plain Python. The result is not trusted either way."""
    try:
        import numpy as np
    except ImportError:
        return _solve_py(A, b)
    return [float(v) for v in np.linalg.solve(np.array(A, dtype=float), np.array(b, dtype=float))]


#: Up to this many unknowns a linear system is solved as a full matrix.
_FULL_MATRIX = 500


def _one_thread():
    """Hold the linear algebra library to one thread, if ``threadpoolctl`` is installed. The sparse
    solver makes many small calls to it, and with many threads these wait for each other: 75 s
    instead of 8 s on a machine with 32 processors. Without ``threadpoolctl``, set the environment
    variable ``OPENBLAS_NUM_THREADS=1`` before Python starts."""
    try:
        from threadpoolctl import threadpool_limits
    except ImportError:
        return nullcontext()
    return threadpool_limits(1)


def _solve_rows(rows, b):
    """Solve a symmetric positive definite system in floats. ``rows[r]`` is a dict ``{column:
    value}`` of the entries that are not 0. Large systems: scipy's sparse solver if it is installed,
    else conjugate gradients in plain Python. The result is not trusted either way."""
    n = len(b)
    if n <= _FULL_MATRIX:
        full = [[0.0] * n for _ in range(n)]
        for r, row in enumerate(rows):
            for s, v in row.items():
                full[r][s] = v
        return _solve(full, b)
    try:
        from scipy.sparse import csc_matrix
        from scipy.sparse.linalg import spsolve
    except ImportError:
        return _conjugate_gradients(rows, b)
    at = [(r, s, v) for r, row in enumerate(rows) for s, v in row.items()]
    A = csc_matrix(([v for _, _, v in at], ([r for r, _, _ in at], [s for _, s, _ in at])), (n, n))
    with _one_thread():
        return [float(v) for v in spsolve(A, b)]


def _conjugate_gradients(rows, b, rel=1e-13):
    """Conjugate gradients, scaled by the diagonal, until the residual is ``rel`` times ``b``."""
    n = len(b)
    at = [list(row.items()) for row in rows]
    diag = [rows[r][r] for r in range(n)]
    x, res = [0.0] * n, [float(v) for v in b]
    z = [v / d for v, d in zip(res, diag)]
    p, rz = z[:], sum(u * v for u, v in zip(res, z))
    stop = rel * rel * sum(v * v for v in res)
    for _ in range(10 * n):
        if sum(v * v for v in res) <= stop:
            break
        Ap = [sum(v * p[s] for s, v in row) for row in at]
        step = rz / sum(u * v for u, v in zip(p, Ap))
        x = [u + step * v for u, v in zip(x, p)]
        res = [u - step * v for u, v in zip(res, Ap)]
        z = [v / d for v, d in zip(res, diag)]
        new = sum(u * v for u, v in zip(res, z))
        p = [u + new / rz * v for u, v in zip(z, p)]
        rz = new
    return x


# ---------------------------------------------------------------------------------------------
# Polynomials in x and y
# ---------------------------------------------------------------------------------------------


def _add(p, q, s=1):
    """``p + s q``."""
    out = dict(p)
    for e, c in q.items():
        out[e] = out.get(e, 0) + s * c
    return {e: c for e, c in out.items() if c != 0}


def _scale(s, p):
    return {e: s * c for e, c in p.items() if s * c != 0}


def _mul(p, q):
    out = {}
    for (i1, j1), c1 in p.items():
        for (i2, j2), c2 in q.items():
            e = (i1 + i2, j1 + j2)
            out[e] = out.get(e, 0) + c1 * c2
    return {e: c for e, c in out.items() if c != 0}


def _diff(p, ax):
    """The derivative along ``x`` (``ax = 0``) or ``y`` (``ax = 1``)."""
    out = {}
    for e, c in p.items():
        if e[ax]:
            f = (e[0] - 1, e[1]) if ax == 0 else (e[0], e[1] - 1)
            out[f] = out.get(f, 0) + c * e[ax]
    return out


def _value(p, x, y):
    return sum((c * x ** i * y ** j for (i, j), c in p.items()), Fraction(0))


def _degree(p):
    return max((i + j for i, j in p), default=-1)


def _pow(p, n):
    out = {(0, 0): Fraction(1)}
    for _ in range(n):
        out = _mul(out, p)
    return out


def _affine(p, lx, ly):
    """``p(lx, ly)``, where ``lx`` and ``ly`` are polynomials."""
    out = {}
    px, py = {}, {}
    for (i, j), c in p.items():
        if i not in px:
            px[i] = _pow(lx, i)
        if j not in py:
            py[j] = _pow(ly, j)
        out = _add(out, _scale(c, _mul(px[i], py[j])))
    return out


def _jq(P0, P1, P2):
    """Twice the signed area (positive when the corners go counterclockwise)."""
    return (P1[0] - P0[0]) * (P2[1] - P0[1]) - (P2[0] - P0[0]) * (P1[1] - P0[1])


_MONO = {}


def _int_mono(P0, P1, P2, i, j):
    """The exact integral of ``x^i y^j`` over the triangle (cached)."""
    key = (P0, P1, P2, i, j)
    if key not in _MONO:
        if len(_MONO) > 200000:
            _MONO.clear()
        lx = _add({(0, 0): P0[0], (1, 0): P1[0] - P0[0]}, {(0, 1): P2[0] - P0[0]})
        ly = _add({(0, 0): P0[1], (1, 0): P1[1] - P0[1]}, {(0, 1): P2[1] - P0[1]})
        q = _mul(_pow(lx, i), _pow(ly, j))      # in (s, t) on 0 ≤ s, t; s + t ≤ 1
        total = sum((c * Fraction(math.factorial(m) * math.factorial(n),
                                  math.factorial(m + n + 2)) for (m, n), c in q.items()),
                    Fraction(0))
        _MONO[key] = abs(_jq(P0, P1, P2)) * total
    return _MONO[key]


def _int_tri(p, P0, P1, P2):
    """The exact integral of ``p`` over the triangle (any orientation)."""
    return sum((c * _int_mono(P0, P1, P2, i, j) for (i, j), c in p.items()), Fraction(0))


def _quad_points(P0, P1, P2):
    """Points and weights that integrate polynomials of degree up to 6 over the triangle (floats;
    4 x 4 Gauss points on the square, folded onto the triangle)."""
    x0, y0 = float(P0[0]), float(P0[1])
    ax, ay = float(P1[0] - P0[0]), float(P1[1] - P0[1])
    bx, by = float(P2[0] - P0[0]), float(P2[1] - P0[1])
    J = abs(ax * by - bx * ay)
    out = []
    for xi, wi in _GAUSS4:
        s_ = (1 + xi) / 2
        for et, wj in _GAUSS4:
            t_ = (1 - s_) * (1 + et) / 2
            out.append((x0 + ax * s_ + bx * t_, y0 + ay * s_ + by * t_,
                        J * wi * wj * (1 - s_) / 4))
    return out


def _floats(p):
    return [(i, j, float(c)) for (i, j), c in p.items()]


def _int_tri_f(p, pts):
    """The integral of ``p`` with the points of ``_quad_points`` (floats)."""
    fp = _floats(p)
    return sum(w * sum(c * x ** i * y ** j for i, j, c in fp) for x, y, w in pts)


def _at_points(p, pts):
    """The values of ``p`` at the points of ``_quad_points`` (floats)."""
    fp = _floats(p)
    return [sum(c * x ** i * y ** j for i, j, c in fp) for x, y, _ in pts]


def _dot(u, v, pts):
    """The integral of the dot product of two fields, each given by its two lists of values at the
    points of ``_quad_points`` (floats)."""
    return sum(w * (a * c + b * d) for a, b, c, d, (_, _, w) in zip(*u, *v, pts))


def _on_side(p, P, Q):
    """``p`` at ``P + t (Q - P)``, as a dict ``{power of t: coefficient}``."""
    lx = {(0, 0): P[0], (1, 0): Q[0] - P[0]}
    ly = {(0, 0): P[1], (1, 0): Q[1] - P[1]}
    q = _affine(p, lx, ly)
    return {i: c for (i, _), c in q.items()}


def _lin(c0, cx, cy):
    return _add({(0, 0): c0}, _add({(1, 0): cx}, {(0, 1): cy}))


def _json(p):
    """The JSON form: rows over powers of ``x``, each over powers of ``y``."""
    if not p:
        return []
    nx = max(i for i, _ in p) + 1
    out = []
    for i in range(nx):
        row = [p.get((i, j), 0) for j in range(max((j for k, j in p if k == i), default=-1) + 1)]
        out.append([_rat(c) for c in row])
    while out and not out[-1]:
        out.pop()
    return out


def _from_json(p):
    out = {}
    for i, row in enumerate(p or []):
        for j, c in enumerate(row):
            v = read_fraction(c)
            if v != 0:
                out[(i, j)] = v
    return out


def _poly(f):
    """A load or a value given as a number, a dict ``{(i, j): c}`` or JSON rows."""
    if f is None:
        return {}
    if isinstance(f, dict):
        return {e: c for e, c in f.items() if c != 0}
    if isinstance(f, (list, tuple)):
        return _from_json(f)
    return {(0, 0): f} if f != 0 else {}


def _solve_exact(rows, rhs):
    """One solution of a consistent linear system, exactly (free unknowns set to 0)."""
    n = len(rows[0]) if rows else 0
    M = [list(r) + [b] for r, b in zip(rows, rhs)]
    pivots, r = [], 0
    for col in range(n):
        piv = next((k for k in range(r, len(M)) if M[k][col] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = 1 / M[r][col]
        M[r] = [v * inv for v in M[r]]
        for k in range(len(M)):
            if k != r and M[k][col] != 0:
                fct = M[k][col]
                M[k] = [a - fct * b for a, b in zip(M[k], M[r])]
        pivots.append(col)
        r += 1
    for k in range(r, len(M)):
        if M[k][-1] != 0:
            raise ValueError("no exact solution (inconsistent system)")
    x = [Fraction(0)] * n
    for k, col in enumerate(pivots):
        x[col] = M[k][-1]
    return x


# ---------------------------------------------------------------------------------------------
# Meshes
# ---------------------------------------------------------------------------------------------


def _nx(i):
    return (i + 1) % 3


def tri_grid(xs, ys, inside=None):
    """A mesh of the squares of a grid, each cut into two triangles.

    ``xs`` and ``ys`` are the grid lines; ``inside(i, j)`` says whether square
    ``[xs[i], xs[i+1]] × [ys[j], ys[j+1]]`` is part of the region (all if ``None``). Returns
    ``(nodes, triangles, boundary)``, with ``boundary`` the list of sides ``(triangle, side)`` on
    the edge of the region."""
    nodes, index, triangles = [], {}, []

    def node(i, j):
        if (i, j) not in index:
            index[(i, j)] = len(nodes)
            nodes.append((xs[i], ys[j]))
        return index[(i, j)]
    for i in range(len(xs) - 1):
        for j in range(len(ys) - 1):
            if inside is not None and not inside(i, j):
                continue
            a, b, c, d = node(i, j), node(i + 1, j), node(i + 1, j + 1), node(i, j + 1)
            triangles += [[a, b, c], [a, c, d]]
    return nodes, triangles, tri_boundary(triangles)


def tri_boundary(triangles):
    """The sides ``(triangle, side)`` that no other triangle shares."""
    sides = {(t[i], t[_nx(i)]) for t in triangles for i in range(3)}
    return [(k, i) for k, t in enumerate(triangles) for i in range(3)
            if (t[_nx(i)], t[i]) not in sides]


def _per_triangle(value, table, n):
    if table is not None:
        if len(table) != n:
            raise ValueError(f"need one value per triangle ({n}), got {len(table)}")
        return list(table)
    return [value] * n


# ---------------------------------------------------------------------------------------------
# Finite elements (floats; not trusted)
# ---------------------------------------------------------------------------------------------


def tri_fem(*, nodes, triangles, a, f, fixed, c=0, g=None, a_cells=None, c_cells=None,
            f_cells=None, fx_cells=None, fy_cells=None):
    """Linear finite elements for ``-div (a grad u - F) + c u = f``, with ``u = g`` on the
    ``fixed`` sides (pairs ``(triangle, side)``) and every other boundary side insulated.
    ``F = (fx, fy)`` is a load on the slope, per triangle (0 if left out); it is used for
    quantities of interest. Returns the value of the solution at each node (floats)."""
    n_t = len(triangles)
    A = _per_triangle(a, a_cells, n_t)
    C = _per_triangle(c, c_cells, n_t)
    F = [_poly(v) for v in _per_triangle(f, f_cells, n_t)]
    FX = [_poly(v) for v in _per_triangle(0, fx_cells, n_t)]
    FY = [_poly(v) for v in _per_triangle(0, fy_cells, n_t)]
    gp = _poly(g)
    P = [(Fraction(x), Fraction(y)) for x, y in nodes]
    held = {}
    for k, i in fixed:
        for nd in (triangles[k][i], triangles[k][_nx(i)]):
            held[nd] = float(_value(gp, *P[nd]))
    free = [nd for nd in range(len(nodes)) if nd not in held]
    col = {nd: r for r, nd in enumerate(free)}
    K = [{} for _ in free]
    rhs = [0.0] * len(free)
    for k, t in enumerate(triangles):
        Q = [P[nd] for nd in t]
        J = _jq(*Q)
        if J <= 0:
            raise ValueError(f"triangle {k}: corners must go counterclockwise")
        lam = [_lin((Q[1][0] * Q[2][1] - Q[2][0] * Q[1][1]) / J, (Q[1][1] - Q[2][1]) / J,
                    (Q[2][0] - Q[1][0]) / J)]
        lam.append(_lin((Q[2][0] * Q[0][1] - Q[0][0] * Q[2][1]) / J, (Q[2][1] - Q[0][1]) / J,
                        (Q[0][0] - Q[2][0]) / J))
        lam.append(_lin((Q[0][0] * Q[1][1] - Q[1][0] * Q[0][1]) / J, (Q[0][1] - Q[1][1]) / J,
                        (Q[1][0] - Q[0][0]) / J))
        area = float(J) / 2
        grads = [(float(lm.get((1, 0), 0)), float(lm.get((0, 1), 0))) for lm in lam]
        ifx, ify = float(_int_tri(FX[k], *Q)), float(_int_tri(FY[k], *Q))
        loads = [float(_int_tri(_mul(F[k], lm), *Q)) + gr[0] * ifx + gr[1] * ify
                 for lm, gr in zip(lam, grads)]
        for r in range(3):
            for s in range(3):
                kv = (float(A[k]) * area * (grads[r][0] * grads[s][0] + grads[r][1] * grads[s][1])
                      + float(C[k]) * area / 12 * (2 if r == s else 1))
                if t[r] in col:
                    if t[s] in col:
                        row = K[col[t[r]]]
                        row[col[t[s]]] = row.get(col[t[s]], 0.0) + kv
                    else:
                        rhs[col[t[r]]] -= kv * held[t[s]]
            if t[r] in col:
                rhs[col[t[r]]] += loads[r]
    sol = _solve_rows(K, rhs) if free else []
    return [held[nd] if nd in held else sol[col[nd]] for nd in range(len(nodes))]


# ---------------------------------------------------------------------------------------------
# The certificate
# ---------------------------------------------------------------------------------------------


def tri_error_certificate(*, nodes, triangles, a, f, U, fixed, insulated=(), c=0, g=None,
                          a_cells=None, c_cells=None, f_cells=None, tol=None, digits=12,
                          fx_cells=None, fy_cells=None) -> dict:
    """A ``tri-error`` certificate for ``-div (a grad u) + c u = f`` on the mesh, with the linear
    finite element solution of node values ``U`` (``tri_fem`` gives them). ``fixed`` and
    ``insulated`` list the boundary sides ``(triangle, side)``; every boundary side must be in one
    of them. ``g`` may be any polynomial: where it is not linear, ``u_h`` gets a correction on
    the triangles along that side, so that it equals ``g`` there exactly.

    ``fx_cells``, ``fy_cells`` give a load on the slope, ``F``, per triangle (the model becomes
    ``-div (a grad u - F) + c u = f``). The ``tri-error`` kind has no field for it; it is used
    for the dual problem of a quantity of interest (``tri_goal``), whose flux goes in ``goal``.

    The balanced flux is built triangle by triangle:

    1. One number per side: how much flows across it. These are chosen close to the flow of
       ``a grad u_h`` (least squares) so that every triangle is balanced, and made exact along a
       spanning tree of the triangles.
    2. In each triangle, the lowest-order field with exactly these flows (Raviart–Thomas), plus a
       field with the rest of the divergence and no flow across any side (solved exactly).
    3. In each triangle, fields with no divergence and no flow across the sides, fitted by least
       squares to bring the flux closer to ``a grad u_h``.

    ``tol`` defaults to the bound found, rounded up. The checker proves that the energy of the
    error, ``Σ ∫ (a |grad u - grad u_h|² + c (u - u_h)²)``, is at most ``tol²`` for every
    solution ``u``."""
    def fr(v):
        return _grid(v, 10 ** digits)
    n_t = len(triangles)
    P = [(fr(x), fr(y)) for x, y in nodes]
    A = [fr(v) for v in _per_triangle(a, a_cells, n_t)]
    C = [fr(v) for v in _per_triangle(c, c_cells, n_t)]
    F = [{e: fr(v) for e, v in _poly(v).items()} for v in _per_triangle(f, f_cells, n_t)]
    gp = {e: fr(v) for e, v in _poly(g).items()}
    FX = [{e: fr(v) for e, v in _poly(v).items()} for v in _per_triangle(0, fx_cells, n_t)]
    FY = [{e: fr(v) for e, v in _poly(v).items()} for v in _per_triangle(0, fy_cells, n_t)]
    fixed = {tuple(s) for s in fixed}
    insulated = {tuple(s) for s in insulated}
    bnd = set(tri_boundary(triangles))
    if fixed & insulated:
        raise ValueError(f"sides both fixed and insulated: {sorted(fixed & insulated)}")
    if bnd != fixed | insulated:
        raise ValueError("every boundary side must be fixed or insulated, and only those: "
                         f"missing {sorted(bnd - fixed - insulated)}, "
                         f"not on the boundary {sorted((fixed | insulated) - bnd)}")
    if not fixed:
        raise ValueError("at least one side must be fixed")
    held = set()
    for k, i in fixed:
        held.update((triangles[k][i], triangles[k][_nx(i)]))
    Uq = [_value(gp, *P[nd]) if nd in held else fr(U[nd]) for nd in range(len(nodes))]
    corner = [[P[nd] for nd in t] for t in triangles]
    for k in range(n_t):
        if _jq(*corner[k]) <= 0:
            raise ValueError(f"triangle {k}: corners must go counterclockwise")
    # The finite element solution on each triangle, exactly.
    uh = []
    for k, t in enumerate(triangles):
        (x0, y0), (x1, y1), (x2, y2) = corner[k]
        u0, u1, u2 = (Uq[nd] for nd in t)
        J = _jq(*corner[k])
        bx = ((u1 - u0) * (y2 - y0) - (u2 - u0) * (y1 - y0)) / J
        by = ((u2 - u0) * (x1 - x0) - (u1 - u0) * (x2 - x0)) / J
        uh.append(_lin(u0 - bx * x0 - by * y0, bx, by))
    # Where g is not linear, a linear u_h cannot equal it along a fixed side. Add, on that
    # triangle, a correction that makes u_h equal g along the side and is 0 on the other two
    # sides (so u_h stays the same on both sides of every shared side).
    for k, i in sorted(fixed):
        Pa, Pb = corner[k][i], corner[k][_nx(i)]
        d = _on_side(_add(gp, uh[k], -1), Pa, Pb)       # g - u_h along the side, in t
        if not d:
            continue
        q = _divide_t_one_minus_t(d, k, i)
        lam_a = _barycentric(corner[k], i)              # 1 at corner i, 0 on the other side
        lam_b = _barycentric(corner[k], _nx(i))         # equals t along the side
        corr = {}
        for m, cm in q.items():
            corr = _add(corr, _scale(cm, _pow(lam_b, m)))
        uh[k] = _add(uh[k], _mul(_mul(lam_a, lam_b), corr))
    rhs = [_add(_scale(C[k], uh[k]), F[k], -1) for k in range(n_t)]     # div σ must equal this
    load = [_int_tri(rhs[k], *corner[k]) for k in range(n_t)]
    # Sides: owner (k, i) -> index; the other triangle sees the flow with the opposite sign.
    by_nodes = {(t[i], t[_nx(i)]): (k, i) for k, t in enumerate(triangles) for i in range(3)}
    side_id, sides = {}, []
    for k, t in enumerate(triangles):
        for i in range(3):
            if (k, i) in insulated or (k, i) in side_id:
                continue
            other = by_nodes.get((t[_nx(i)], t[i]))
            side_id[(k, i)] = (len(sides), 1)
            if other is not None:
                side_id[other] = (len(sides), -1)
            sides.append((k, i, other))

    def normal(k, i):
        Pa, Pb = corner[k][i], corner[k][_nx(i)]
        return (Pb[1] - Pa[1], -(Pb[0] - Pa[0]))     # outward, as long as the side

    def grad_flow(k, i):
        nu = normal(k, i)
        dn = _add(_scale(nu[0], _diff(uh[k], 0)), _scale(nu[1], _diff(uh[k], 1)))
        along = _on_side(dn, corner[k][i], corner[k][_nx(i)])
        load_n = _on_side(_add(_scale(nu[0], FX[k]), _scale(nu[1], FY[k])), corner[k][i],
                          corner[k][_nx(i)])
        return float(A[k] * sum(c / (m + 1) for m, c in along.items())
                     - sum(c / (m + 1) for m, c in load_n.items()))
    target = []
    for k, i, other in sides:
        tg = grad_flow(k, i)
        if other is not None:
            tg = (tg - grad_flow(*other)) / 2
        target.append(tg)
    # 1. Least squares: the flows closest to the target that balance every triangle.
    L = [{} for _ in range(n_t)]
    res = [float(load[k]) for k in range(n_t)]
    cols = []
    for s, (k, i, other) in enumerate(sides):
        entries = [(k, 1.0)] + ([(other[0], -1.0)] if other is not None else [])
        cols.append(entries)
        for r, sg in entries:
            res[r] -= sg * target[s]
        for r1, b1 in entries:
            for r2, b2 in entries:
                L[r1][r2] = L[r1].get(r2, 0.0) + b1 * b2
    lam = _solve_rows(L, res)
    flow = [fr(target[s] + sum(sg * lam[r] for r, sg in cols[s])) for s in range(len(sides))]
    # Make the balance exact: spanning trees grown from triangles with a fixed side.
    parent, order = {}, []
    for k in range(n_t):
        for i in range(3):
            if (k, i) in fixed and k not in parent:
                parent[k] = (side_id[(k, i)], None)
                order.append(k)
    for k in order:                             # breadth first; `order` grows as we go
        t = triangles[k]
        for i in range(3):
            other = by_nodes.get((t[_nx(i)], t[i]))
            if other is not None and other[0] not in parent:
                parent[other[0]] = (side_id[other], k)
                order.append(other[0])
    for k in range(n_t):
        if k not in parent:
            raise ValueError(f"triangle {k}: this part of the region has no fixed side")

    def out_flow(k, i):
        if (k, i) not in side_id:
            return Fraction(0)
        s, sg = side_id[(k, i)]
        return sg * flow[s]
    left = [load[k] - sum(out_flow(k, i) for i in range(3)) for k in range(n_t)]
    for k in reversed(order):
        (s, sg), p = parent[k]
        flow[s] += sg * left[k]                 # k now sends out exactly its load
        if p is not None:
            left[p] += left[k]                  # the parent receives it
        left[k] = Fraction(0)
    # 2. In each triangle: Raviart–Thomas part with these flows, plus an exact particular part.
    sig = []
    for k in range(n_t):
        Q = corner[k]
        J = _jq(*Q)
        sx, sy = {}, {}
        for i in range(3):
            opp = Q[(i + 2) % 3]
            w = out_flow(k, i) / J
            sx = _add(sx, _lin(-w * opp[0], w, 0))
            sy = _add(sy, _lin(-w * opp[1], 0, w))
        r0 = _add(rhs[k], {(0, 0): load[k] * 2 / J}, -1)
        if r0:
            px, py = _particular(r0, Q)
            sx, sy = _add(sx, px), _add(sy, py)
        sig.append((sx, sy))
    # 3. Divergence-free fields with no flow across the sides: curl (b q), b = product of the
    # three side lines, q in {1, x, y}; fitted by least squares to a grad u_h.
    for k in range(n_t):
        Q = corner[k]
        b = {(0, 0): Fraction(1)}
        for i in range(3):
            Pa, Pb = Q[i], Q[_nx(i)]
            b = _mul(b, _lin(Pa[0] * Pb[1] - Pb[0] * Pa[1], Pa[1] - Pb[1], Pb[0] - Pa[0]))
        fields = []
        for q in ({(0, 0): Fraction(1)}, {(1, 0): Fraction(1)}, {(0, 1): Fraction(1)}):
            psi = _mul(b, q)
            fields.append((_diff(psi, 1), _scale(-1, _diff(psi, 0))))
        tx = _add(_add(sig[k][0], FX[k]), _scale(A[k], _diff(uh[k], 0)), -1)
        ty = _add(_add(sig[k][1], FY[k]), _scale(A[k], _diff(uh[k], 1)), -1)
        pts = _quad_points(*Q)
        at = [(_at_points(u[0], pts), _at_points(u[1], pts)) for u in fields]
        miss = (_at_points(tx, pts), _at_points(ty, pts))
        G = [[_dot(u, v, pts) for v in at] for u in at]
        rh = [-_dot(u, miss, pts) for u in at]
        scale = max(abs(G[r][r]) for r in range(3))
        if scale > 0:
            cf = _solve([[G[r][s] + 1e-12 * scale * (r == s) for s in range(3)] for r in range(3)],
                        rh)
            sx, sy = sig[k]
            for coef, (fx, fy) in zip(cf, fields):
                q = fr(coef)
                sx, sy = _add(sx, _scale(q, fx)), _add(sy, _scale(q, fy))
            sig[k] = (sx, sy)
    # So far the field balances as ``σ - F``; the flux itself is that plus ``F``.
    sig = [(_add(sx, FX[k]), _add(sy, FY[k])) for k, (sx, sy) in enumerate(sig)]
    if tol is None:
        # The bound in floats, with a small margin; the checker computes it exactly.
        eta2 = 0.0
        for k, Q in enumerate(corner):
            tx = _add(sig[k][0], _scale(A[k], _diff(uh[k], 0)), -1)
            ty = _add(sig[k][1], _scale(A[k], _diff(uh[k], 1)), -1)
            pts = _quad_points(*Q)
            miss = (_at_points(tx, pts), _at_points(ty, pts))
            eta2 += _dot(miss, miss, pts) / float(A[k])
        tol = Fraction(math.sqrt(eta2) * (1 + 1e-6) + 1e-12).limit_denominator(10 ** 12)
    cert = {"kind": "tri-error",
            "nodes": [[_rat(x), _rat(y)] for x, y in P],
            "triangles": [list(t) for t in triangles],
            "a": _rat(A[0]),
            "f": _json(F[0]),
            "uh": [_json(p) for p in uh],
            "sx": [_json(s[0]) for s in sig],
            "sy": [_json(s[1]) for s in sig],
            "fixed": sorted([k, i] for k, i in fixed),
            "tol": _rat(Fraction(tol))}
    if insulated:
        cert["insulated"] = sorted([k, i] for k, i in insulated)
    if any(v != A[0] for v in A):
        cert["aCells"] = [_rat(v) for v in A]
    if any(C):
        if all(v == C[0] for v in C):
            cert["c"] = _rat(C[0])
        else:
            cert["cCells"] = [_rat(v) for v in C]
    if any(p != F[0] for p in F):
        cert["fCells"] = [_json(p) for p in F]
    if gp:
        cert["g"] = _json(gp)
    return cert


def _barycentric(Q, j):
    """The linear function that is 1 at corner ``j`` of triangle ``Q`` and 0 on the opposite
    side."""
    Pa, Pb = Q[_nx(j)], Q[_nx(_nx(j))]
    J = _jq(*Q)
    return _lin((Pa[0] * Pb[1] - Pb[0] * Pa[1]) / J, (Pa[1] - Pb[1]) / J, (Pb[0] - Pa[0]) / J)


def _divide_t_one_minus_t(d, k, i):
    """``q`` with ``d(t) = t (1 - t) q(t)``; ``d`` must be 0 at ``t = 0`` and ``t = 1``."""
    top = max(d)
    if d.get(0, 0) != 0 or sum(d.values()) != 0:
        raise ValueError(f"triangle {k}, side {i}: u_h differs from g at a corner of a fixed side")
    e = [d.get(m + 1, Fraction(0)) for m in range(top)]          # d(t) / t
    q, run = {}, Fraction(0)
    for m in range(top - 1):                                     # e(t) / (1 - t)
        run += e[m]
        if run != 0:
            q[m] = run
    return q


def _particular(r0, Q):
    """A field with divergence ``r0`` (whose integral over the triangle is 0) and no flow across
    any side of the triangle ``Q``, solved exactly among polynomial fields of one degree more."""
    D = _degree(r0) + 1
    mons = [(i, d - i) for d in range(D + 1) for i in range(d + 1)]
    n = len(mons)
    rows, rhs = [], []
    # div: the coefficient of each monomial of degree < D.
    for (i, j) in [(i, d - i) for d in range(D) for i in range(d + 1)]:
        row = [Fraction(0)] * (2 * n)
        for m, (a, b) in enumerate(mons):
            if (a - 1, b) == (i, j):
                row[m] += a
            if (a, b - 1) == (i, j):
                row[n + m] += b
        rows.append(row)
        rhs.append(r0.get((i, j), Fraction(0)))
    # no flow across each side: (sx, sy) · normal = 0 along it, as a polynomial in t.
    for i in range(3):
        Pa, Pb = Q[i], Q[_nx(i)]
        nu = (Pb[1] - Pa[1], -(Pb[0] - Pa[0]))
        cols = [_on_side({e: Fraction(1)}, Pa, Pb) for e in mons]
        for d in range(D + 1):
            row = [nu[0] * cols[m].get(d, 0) for m in range(n)] + \
                  [nu[1] * cols[m].get(d, 0) for m in range(n)]
            rows.append(row)
            rhs.append(Fraction(0))
    x = _solve_exact(rows, rhs)
    return ({e: x[m] for m, e in enumerate(mons) if x[m] != 0},
            {e: x[n + m] for m, e in enumerate(mons) if x[n + m] != 0})


def tri_eta2(A, corner, uh, sig) -> Fraction:
    """The bound ``η² = Σ ∫ |σ - a grad u_h|² / a``, exactly."""
    total = Fraction(0)
    for k, Q in enumerate(corner):
        tx = _add(sig[k][0], _scale(A[k], _diff(uh[k], 0)), -1)
        ty = _add(sig[k][1], _scale(A[k], _diff(uh[k], 1)), -1)
        total += _int_tri(_add(_mul(tx, tx), _mul(ty, ty)), *Q) / A[k]
    return total


def tri_energy(cert) -> Fraction:
    """``Σ ∫ (a |grad u_h|² + c u_h²)`` for the solution in a certificate: the size the error is
    compared with."""
    n_t = len(cert["triangles"])
    A = ([read_fraction(r) for r in cert["aCells"]] if "aCells" in cert
         else [read_fraction(cert["a"])] * n_t)
    if "cCells" in cert:
        C = [read_fraction(r) for r in cert["cCells"]]
    else:
        c = cert.get("c", 0)
        C = [read_fraction(c)] * n_t
    P = [(read_fraction(x), read_fraction(y)) for x, y in cert["nodes"]]
    total = Fraction(0)
    for k, t in enumerate(cert["triangles"]):
        Q = [P[nd] for nd in t]
        u = _from_json(cert["uh"][k])
        ux, uy = _diff(u, 0), _diff(u, 1)
        total += _int_tri(_add(_scale(A[k], _add(_mul(ux, ux), _mul(uy, uy))),
                               _scale(C[k], _mul(u, u))), *Q)
    return total


def _cert_mesh(cert):
    """The mesh and the model of a ``tri-error`` certificate, as fractions."""
    n_t = len(cert["triangles"])

    def fl(r):
        return read_fraction(r)
    P = [(fl(x), fl(y)) for x, y in cert["nodes"]]
    A = [fl(r) for r in cert["aCells"]] if "aCells" in cert else [fl(cert["a"])] * n_t
    if "cCells" in cert:
        C = [fl(r) for r in cert["cCells"]]
    else:
        C = [fl(cert.get("c", 0))] * n_t
    F = ([_from_json(p) for p in cert["fCells"]] if "fCells" in cert
         else [_from_json(cert["f"])] * n_t)
    corner = [[P[nd] for nd in t] for t in cert["triangles"]]
    return P, A, C, F, corner


def tri_goal(cert, *, weight=None, weight_x=None, weight_y=None, digits=9,
             flux_digits=12) -> dict:
    """Add a quantity of interest to a ``tri-error`` certificate, with a proved range.

    The quantity is ``Q(u) = Σ ∫ (weight · u + weight_x · ∂u/∂x + weight_y · ∂u/∂y)`` over the
    triangles. Each weight is a list with one value per triangle, or one value for all of them
    (a number or a dict ``{(i, j): c}``), or ``None`` for 0. Examples: ``weight = 2`` everywhere
    gives the torsion
    constant from Prandtl's stress function; ``weight_y = 1 / area`` on a few triangles gives
    the average of ``∂u/∂y`` over them.

    It solves the dual problem (same mesh and model, load ``weight`` and ``(weight_x,
    weight_y)`` on the slope, 0 on the fixed sides), builds its balanced flux, and computes the
    estimate ``Q(u_h) + Σ ∫ (f z_h - a grad u_h · grad z_h - c u_h z_h)`` exactly. The range is
    the estimate plus or minus ``tol · goal.tol``, rounded outwards to ``digits`` decimals
    (``flux_digits``: the ``digits`` of ``tri_error_certificate`` for the dual problem). The
    checker proves that ``Q(u)`` lies in it for every solution ``u``. Returns a new
    certificate."""
    n_t = len(cert["triangles"])
    P, A, C, F, corner = _cert_mesh(cert)

    def cells(w):
        if w is None:
            return [{}] * n_t
        if isinstance(w, list):
            return [{e: Fraction(c) for e, c in _poly(v).items()} for v in w]
        return [{e: Fraction(c) for e, c in _poly(w).items()}] * n_t
    W0, WX, WY = cells(weight), cells(weight_x), cells(weight_y)
    fixed = [tuple(s) for s in cert.get("fixed", [])]
    insulated = [tuple(s) for s in cert.get("insulated", [])]
    mesh = dict(nodes=P, triangles=cert["triangles"], a=A[0], a_cells=A, c=C[0], c_cells=C,
                f=0, f_cells=W0, fx_cells=WX, fy_cells=WY, fixed=fixed)
    Z = tri_fem(**mesh)
    dual = tri_error_certificate(U=Z, insulated=insulated, digits=flux_digits, **mesh)
    uh = [_from_json(p) for p in cert["uh"]]
    zh = [_from_json(p) for p in dual["uh"]]
    est = Fraction(0)
    for k, Q in enumerate(corner):
        ux, uy, zx, zy = _diff(uh[k], 0), _diff(uh[k], 1), _diff(zh[k], 0), _diff(zh[k], 1)
        goal = _add(_mul(W0[k], uh[k]), _add(_mul(WX[k], ux), _mul(WY[k], uy)))
        rest = _add(_mul(F[k], zh[k]), _add(_scale(A[k], _add(_mul(ux, zx), _mul(uy, zy))),
                                            _scale(C[k], _mul(uh[k], zh[k]))), -1)
        est += _int_tri(_add(goal, rest), *Q)
    tol = read_fraction(cert["tol"])
    tol_d = read_fraction(dual["tol"])
    w = tol * tol_d
    scale = 10 ** digits
    lo = Fraction(math.floor((est - w) * scale), scale)
    hi = Fraction(math.ceil((est + w) * scale), scale)
    goal = {}
    for name, W in (("weight", W0), ("weightX", WX), ("weightY", WY)):
        if any(W):
            goal[name] = [_json(p) for p in W]
    goal.update(zh=dual["uh"], sx=dual["sx"], sy=dual["sy"], tol=dual["tol"], lo=_rat(lo),
                hi=_rat(hi))
    out = dict(cert)
    out["goal"] = goal
    return out


def tri_goal_estimate(cert) -> tuple[Fraction, Fraction]:
    """The middle and the half-width of the range in a certificate with a ``goal`` (as
    ``tri_goal`` made it): ``((lo + hi) / 2, (hi - lo) / 2)``."""
    lo = read_fraction(cert["goal"]["lo"])
    hi = read_fraction(cert["goal"]["hi"])
    return (lo + hi) / 2, (hi - lo) / 2


# ---------------------------------------------------------------------------------------------
# A lower bound on the error, and the effectivity of a recovered-flux estimate
# ---------------------------------------------------------------------------------------------


def _floor_digits(x: float, digits: int) -> Fraction:
    """``x`` rounded down to ``digits`` decimals."""
    return Fraction(math.floor(x * 10 ** digits), 10 ** digits)


def _ceil_digits(x: float, digits: int) -> Fraction:
    """``x`` rounded up to ``digits`` decimals."""
    return Fraction(math.ceil(x * 10 ** digits), 10 ** digits)


def tri_lower(cert, *, digits=12, margin=1e-6) -> dict:
    """Add a proved **lower** bound on the error to a ``tri-error`` certificate (``lower``).

    The test function ``w`` approximates the error ``u - u_h`` in a richer space: one quadratic
    bubble on each side that is not fixed (``4 λ_i λ_j``, shared by the two triangles of a side)
    and one cubic bubble in each triangle (``27 λ_0 λ_1 λ_2``). Its coefficients solve, in
    floats, ``Σ ∫ (a ∇w · ∇v + c w v) = Σ ∫ (f v - a ∇u_h · ∇v - c u_h v)`` for every bubble
    ``v`` (a hierarchical error estimate). The checker computes, exactly,
    ``r = Σ ∫ (f w - a ∇u_h · ∇w - c u_h w)`` and ``N = Σ ∫ (a |∇w|² + c w²)``, and proves that
    the energy of the error of every solution is at least ``r² / N``. ``lo`` is the square root
    of that, rounded down with a relative ``margin``. Returns a new certificate."""
    n_t = len(cert["triangles"])
    P, A, C, F, corner = _cert_mesh(cert)
    tris = cert["triangles"]
    uh = [_from_json(p) for p in cert["uh"]]
    fixed = {tuple(s) for s in cert.get("fixed", [])}
    # Degrees of freedom: one per side that is not fixed (shared sides once), one per triangle.
    by_nodes = {(t[i], t[_nx(i)]): (k, i) for k, t in enumerate(tris) for i in range(3)}
    side_dof = {}
    n_dof = 0
    for k, t in enumerate(tris):
        for i in range(3):
            if (k, i) in fixed or (k, i) in side_dof:
                continue
            side_dof[(k, i)] = n_dof
            other = by_nodes.get((t[_nx(i)], t[i]))
            if other is not None:
                side_dof[other] = n_dof
            n_dof += 1
    inner_dof = list(range(n_dof, n_dof + n_t))
    n_dof += n_t
    # The bubbles of each triangle, exactly, with their degrees of freedom.
    basis = []
    for k in range(n_t):
        Q = corner[k]
        lam = [_barycentric(Q, j) for j in range(3)]
        loc = [(side_dof[(k, i)], _scale(4, _mul(lam[i], lam[_nx(i)])))
               for i in range(3) if (k, i) in side_dof]
        loc.append((inner_dof[k], _scale(27, _mul(_mul(lam[0], lam[1]), lam[2]))))
        basis.append(loc)
    K = [[0.0] * n_dof for _ in range(n_dof)]
    rhs = [0.0] * n_dof
    for k in range(n_t):
        pts = _quad_points(*corner[k])
        ux, uy = _diff(uh[k], 0), _diff(uh[k], 1)
        grads = [(_diff(b, 0), _diff(b, 1)) for _, b in basis[k]]
        for r, (dr, br) in enumerate(basis[k]):
            res = _add(_mul(F[k], br), _add(_scale(A[k], _add(_mul(ux, grads[r][0]),
                                                                _mul(uy, grads[r][1]))),
                                            _scale(C[k], _mul(uh[k], br))), -1)
            rhs[dr] += _int_tri_f(res, pts)
            for s_, (ds, bs) in enumerate(basis[k]):
                e = _add(_scale(A[k], _add(_mul(grads[r][0], grads[s_][0]),
                                           _mul(grads[r][1], grads[s_][1]))),
                         _scale(C[k], _mul(br, bs)))
                K[dr][ds] += _int_tri_f(e, pts)
    coef = _solve(K, rhs)
    cq = [_grid(v, 10 ** digits) for v in coef]
    w = []
    for k in range(n_t):
        p = {}
        for d, b in basis[k]:
            p = _add(p, _scale(cq[d], b))
        w.append(p)
    # r and N, exactly, as the checker computes them.
    r = N = Fraction(0)
    for k in range(n_t):
        Q = corner[k]
        wx, wy = _diff(w[k], 0), _diff(w[k], 1)
        ux, uy = _diff(uh[k], 0), _diff(uh[k], 1)
        r += _int_tri(_add(_mul(F[k], w[k]), _add(_scale(A[k], _add(_mul(ux, wx), _mul(uy, wy))),
                                                  _scale(C[k], _mul(uh[k], w[k]))), -1), *Q)
        N += _int_tri(_add(_scale(A[k], _add(_mul(wx, wx), _mul(wy, wy))),
                           _scale(C[k], _mul(w[k], w[k]))), *Q)
    if r <= 0 or N <= 0:
        raise ValueError("the bubbles find no error to bound from below (r ≤ 0)")
    lo = _floor_digits(math.sqrt(float(r * r / N)) * (1 - margin), digits)
    out = dict(cert)
    out["lower"] = {"w": [_json(p) for p in w], "lo": _rat(lo)}
    return out


def _recover(cert, method):
    """A continuous linear flux from the slopes of ``u_h``: its value at each corner, by patch
    recovery (``"spr"``) or by an average weighted by area (``"average"``)."""
    P, A, C, F, corner = _cert_mesh(cert)
    tris = cert["triangles"]
    uh = [_from_json(p) for p in cert["uh"]]
    flux, cen, area = [], [], []
    for k, Q in enumerate(corner):
        cx = sum(q[0] for q in Q) / 3
        cy = sum(q[1] for q in Q) / 3
        cen.append((float(cx), float(cy)))
        area.append(float(_jq(*Q)) / 2)
        flux.append((float(A[k] * _value(_diff(uh[k], 0), cx, cy)),
                     float(A[k] * _value(_diff(uh[k], 1), cx, cy))))
    patch = {}
    for k, t in enumerate(tris):
        for nd in t:
            patch.setdefault(nd, []).append(k)
    nodal = {}
    for nd, ks in patch.items():
        avg = tuple(sum(area[k] * flux[k][d] for k in ks) / sum(area[k] for k in ks)
                    for d in range(2))
        nodal[nd] = avg
        if method == "average" or len(ks) < 3:
            continue
        # Least squares fit of a + b ξ + c η over the patch centroids, in coordinates scaled
        # to [-1, 1] on the patch, evaluated at the corner.
        xs = [cen[k][0] for k in ks]
        ys = [cen[k][1] for k in ks]
        x0, x1, y0, y1 = min(xs), max(xs), min(ys), max(ys)
        if x1 <= x0 or y1 <= y0:
            continue

        def sc(x, y):
            return (-1 + 2 * (x - x0) / (x1 - x0), -1 + 2 * (y - y0) / (y1 - y0))
        rows = [(1.0, *sc(*cen[k])) for k in ks]
        M = [[sum(r[i] * r[j] for r in rows) for j in range(3)] for i in range(3)]
        det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
               - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
               + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
        if abs(det) < 1e-9 * max(1.0, abs(M[0][0])) ** 3:
            continue
        xi, eta = sc(float(P[nd][0]), float(P[nd][1]))
        val = []
        for d in range(2):
            b = [sum(r[i] * flux[k][d] for r, k in zip(rows, ks)) for i in range(3)]
            c = _solve_py([row[:] for row in M], b)
            val.append(c[0] + c[1] * xi + c[2] * eta)
        nodal[nd] = tuple(val)
    return nodal


def tri_recovered(cert, *, method="spr", digits=12, margin=1e-6) -> dict:
    """Add a recovered flux and a proved range for the effectivity index of its estimate
    (``recovered``) to a ``tri-error`` certificate that has a ``lower`` bound (``tri_lower``).

    The recovered flux ``σ*`` is continuous and linear on each triangle, with its values at the
    corners taken from the slopes ``a ∇u_h`` around each corner: by superconvergent patch recovery
    (``method="spr"``: a least squares plane through the values at the centroids of the
    triangles around the corner), or by their average weighted by
    area (``"average"``). Its estimate ``η*² = Σ ∫ |σ* - a ∇u_h|² / a`` is what a
    Zienkiewicz–Zhu error estimator reports; it is not a bound. With the proved
    ``lo² ≤ E ≤ tol²``, the effectivity index ``η* / √E`` lies in ``[η* / tol, η* / lo]``, which
    the checker proves. The ends are rounded outwards with a relative ``margin``. Returns a new
    certificate."""
    if "lower" not in cert:
        raise ValueError("the certificate needs a lower bound first (tri_lower)")
    if method not in ("spr", "average"):
        raise ValueError(f"unknown method {method!r}: use 'spr' or 'average'")
    P, A, C, F, corner = _cert_mesh(cert)
    tris = cert["triangles"]
    uh = [_from_json(p) for p in cert["uh"]]
    nodal = _recover(cert, method)
    nodal = {nd: tuple(_grid(v, 10 ** digits) for v in vals) for nd, vals in nodal.items()}
    sx, sy = [], []
    for k, t in enumerate(tris):
        Q = corner[k]
        lam = [_barycentric(Q, j) for j in range(3)]
        px, py = {}, {}
        for j, nd in enumerate(t):
            px = _add(px, _scale(nodal[nd][0], lam[j]))
            py = _add(py, _scale(nodal[nd][1], lam[j]))
        sx.append(px)
        sy.append(py)
    est = tri_eta2(A, corner, uh, list(zip(sx, sy)))
    tol = read_fraction(cert["tol"])
    lo = read_fraction(cert["lower"]["lo"])
    eta = math.sqrt(float(est))
    t_lo = _floor_digits(eta / float(tol) * (1 - margin), 6)
    t_hi = _ceil_digits(eta / float(lo) * (1 + margin), 6)
    out = dict(cert)
    out["recovered"] = {"sx": [_json(p) for p in sx], "sy": [_json(p) for p in sy],
                        "effectivity": [_rat(t_lo), _rat(t_hi)]}
    return out
