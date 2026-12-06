"""Finite elements on a mesh of triangles, and the ``tri-error`` certificate.

The model: ``-div (a grad u) + c u = f`` on a region made of triangles; each side on the edge of
the region is either fixed (``u = g``) or insulated (nothing flows across it). ``tri_fem`` solves
it with linear elements (floats, not trusted). ``tri_error_certificate`` turns its answer into a
certificate: the solution as exact polynomials, and a balanced flux. The Lean checker then proves
a bound on the energy of the error (``Englib.Core.HypercircleTri``).

A polynomial is kept here as a dict ``{(i, j): coefficient}`` for ``x^i y^j``. In JSON it is a
list of rows: row ``i`` holds the coefficients of ``x^i y^0, x^i y^1, ...``.

A mesh is a list of ``nodes`` ``(x, y)`` and a list of ``triangles``: three node indices,
counterclockwise. Side ``i`` of a triangle goes from its corner ``i`` to corner ``(i + 1) % 3``.
"""

from __future__ import annotations

import math
from fractions import Fraction

from . import _GAUSS4, _frac, _rat
from . import _solve as _solve_py


def _solve(A, b):
    """Solve a dense linear system in floats: with numpy if it is installed (much faster on large
    meshes), else in plain Python. The result is not trusted either way."""
    try:
        import numpy as np
    except ImportError:
        return _solve_py(A, b)
    return [float(v) for v in np.linalg.solve(np.array(A, dtype=float), np.array(b, dtype=float))]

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
            v = Fraction(c["num"], c["den"]) if isinstance(c, dict) else Fraction(c)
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
            f_cells=None):
    """Linear finite elements for ``-div (a grad u) + c u = f``, with ``u = g`` on the
    ``fixed`` sides (pairs ``(triangle, side)``) and every other boundary side insulated.
    Returns the value of the solution at each node (floats)."""
    n_t = len(triangles)
    A = _per_triangle(a, a_cells, n_t)
    C = _per_triangle(c, c_cells, n_t)
    F = [_poly(v) for v in _per_triangle(f, f_cells, n_t)]
    gp = _poly(g)
    P = [(Fraction(x), Fraction(y)) for x, y in nodes]
    held = {}
    for k, i in fixed:
        for nd in (triangles[k][i], triangles[k][_nx(i)]):
            held[nd] = float(_value(gp, *P[nd]))
    free = [nd for nd in range(len(nodes)) if nd not in held]
    col = {nd: r for r, nd in enumerate(free)}
    K = [[0.0] * len(free) for _ in free]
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
        loads = [float(_int_tri(_mul(F[k], lm), *Q)) for lm in lam]
        for r in range(3):
            for s in range(3):
                kv = (float(A[k]) * area * (grads[r][0] * grads[s][0] + grads[r][1] * grads[s][1])
                      + float(C[k]) * area / 12 * (2 if r == s else 1))
                if t[r] in col:
                    if t[s] in col:
                        K[col[t[r]]][col[t[s]]] += kv
                    else:
                        rhs[col[t[r]]] -= kv * held[t[s]]
            if t[r] in col:
                rhs[col[t[r]]] += loads[r]
    sol = _solve(K, rhs) if free else []
    return [held[nd] if nd in held else sol[col[nd]] for nd in range(len(nodes))]


# ---------------------------------------------------------------------------------------------
# The certificate
# ---------------------------------------------------------------------------------------------


def tri_error_certificate(*, nodes, triangles, a, f, U, fixed, insulated=(), c=0, g=None,
                          a_cells=None, c_cells=None, f_cells=None, tol=None, digits=12) -> dict:
    """A ``tri-error`` certificate for ``-div (a grad u) + c u = f`` on the mesh, with the linear
    finite element solution of node values ``U`` (``tri_fem`` gives them). ``fixed`` and
    ``insulated`` list the boundary sides ``(triangle, side)``; every boundary side must be in one
    of them. ``g`` must be linear (or a constant), since linear elements match nothing else
    exactly on a side.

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
        return _frac(v, 10 ** digits)
    n_t = len(triangles)
    P = [(fr(x), fr(y)) for x, y in nodes]
    A = [fr(v) for v in _per_triangle(a, a_cells, n_t)]
    C = [fr(v) for v in _per_triangle(c, c_cells, n_t)]
    F = [{e: fr(v) for e, v in _poly(v).items()} for v in _per_triangle(f, f_cells, n_t)]
    gp = {e: fr(v) for e, v in _poly(g).items()}
    if _degree(gp) > 1:
        raise ValueError("g must be linear: linear elements cannot match it on a side")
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
        return float(A[k] * (uh[k].get((1, 0), 0) * nu[0] + uh[k].get((0, 1), 0) * nu[1]))
    target = []
    for k, i, other in sides:
        tg = grad_flow(k, i)
        if other is not None:
            tg = (tg - grad_flow(*other)) / 2
        target.append(tg)
    # 1. Least squares: the flows closest to the target that balance every triangle.
    L = [[0.0] * n_t for _ in range(n_t)]
    res = [float(load[k]) for k in range(n_t)]
    cols = []
    for s, (k, i, other) in enumerate(sides):
        entries = [(k, 1.0)] + ([(other[0], -1.0)] if other is not None else [])
        cols.append(entries)
        for r, sg in entries:
            res[r] -= sg * target[s]
        for r1, b1 in entries:
            for r2, b2 in entries:
                L[r1][r2] += b1 * b2
    lam = _solve(L, res)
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
        tx = _add(sig[k][0], _scale(A[k], _diff(uh[k], 0)), -1)
        ty = _add(sig[k][1], _scale(A[k], _diff(uh[k], 1)), -1)
        pts = _quad_points(*Q)
        G = [[_int_tri_f(_add(_mul(u[0], v[0]), _mul(u[1], v[1])), pts) for v in fields]
             for u in fields]
        rh = [-_int_tri_f(_add(_mul(u[0], tx), _mul(u[1], ty)), pts) for u in fields]
        scale = max(abs(G[r][r]) for r in range(3))
        if scale > 0:
            cf = _solve([[G[r][s] + 1e-12 * scale * (r == s) for s in range(3)] for r in range(3)],
                        rh)
            sx, sy = sig[k]
            for coef, (fx, fy) in zip(cf, fields):
                q = fr(coef)
                sx, sy = _add(sx, _scale(q, fx)), _add(sy, _scale(q, fy))
            sig[k] = (sx, sy)
    if tol is None:
        # The bound in floats, with a small margin; the checker computes it exactly.
        eta2 = 0.0
        for k, Q in enumerate(corner):
            tx = _add(sig[k][0], _scale(A[k], _diff(uh[k], 0)), -1)
            ty = _add(sig[k][1], _scale(A[k], _diff(uh[k], 1)), -1)
            eta2 += _int_tri_f(_add(_mul(tx, tx), _mul(ty, ty)), _quad_points(*Q)) / float(A[k])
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
    A = ([Fraction(r["num"], r["den"]) for r in cert["aCells"]] if "aCells" in cert
         else [Fraction(cert["a"]["num"], cert["a"]["den"])] * n_t)
    if "cCells" in cert:
        C = [Fraction(r["num"], r["den"]) for r in cert["cCells"]]
    else:
        c = cert.get("c", {"num": 0, "den": 1})
        C = [Fraction(c["num"], c["den"])] * n_t
    P = [(Fraction(x["num"], x["den"]), Fraction(y["num"], y["den"])) for x, y in cert["nodes"]]
    total = Fraction(0)
    for k, t in enumerate(cert["triangles"]):
        Q = [P[nd] for nd in t]
        u = _from_json(cert["uh"][k])
        ux, uy = _diff(u, 0), _diff(u, 1)
        total += _int_tri(_add(_scale(A[k], _add(_mul(ux, ux), _mul(uy, uy))),
                               _scale(C[k], _mul(u, u))), *Q)
    return total
