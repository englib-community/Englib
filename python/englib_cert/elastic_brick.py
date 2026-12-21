"""3D linear elasticity on a solid made of bricks, and the ``elastic-brick-error`` certificate.

The model: a solid made of bricks of a grid, small displacements, a linear material ``σ = C ε``
in Voigt's notation (strain ``(ε_xx, ε_yy, ε_zz, γ_yz, γ_xz, γ_xy)``, stress
``(σ_xx, σ_yy, σ_zz, σ_yz, σ_xz, σ_xy)``), a load ``b`` per unit of volume, and on each face on
the boundary either fixed parts of the displacement (``u = g``) or a traction ``t`` (force per
unit of area). ``elastic_brick_fem`` solves it with trilinear elements (floats, not trusted).
``elastic_brick_error_certificate`` turns its answer into a certificate: the displacement as
exact polynomials and a balanced stress. The Lean checker then proves a bound on the energy of
the error (``Englib.Core.FiniteElement.ElasBrick``).

The balanced stress comes from three Maxwell stress functions ``A``, ``B``, ``C``:
``σ_xx = B_zz + C_yy``, ``σ_yy = C_xx + A_zz``, ``σ_zz = A_yy + B_xx``, ``σ_yz = -A_yz``,
``σ_xz = -B_xz``, ``σ_xy = -C_xy``. Such a stress is symmetric and balances no load, and its
traction across a face depends only on the values and the slopes of the functions on the face.
Each function is a tricubic Hermite polynomial on each brick, continuous with its slope across
the faces (at each node: the value, the three first derivatives, the three mixed second ones and
the mixed third one), so the traction is the same seen from both bricks of every face, for any
values of these numbers: they can be rounded to fractions and every check stays exact. The loads
on the boundary fix some of them (solved exactly); the others are fitted by least squares to the
stress of the finite element solution. A load ``b`` that is the same polynomial everywhere adds
``σ_xx = -∫ b_x dx``, ``σ_yy = -∫ b_y dy``, ``σ_zz = -∫ b_z dz``.

A polynomial is kept as a dict ``{(i, j, k): coefficient}`` for ``x^i y^j z^k``, as in ``brick``.
``bricks`` lists the bricks of the solid as grid indices ``(i, j, k)`` (all of the grid if left
out); a brick is named by its position ``n`` in that list. ``faces`` maps ``(n, face)``, with
``face`` among ``"xMin"``, ``"xMax"``, ``"yMin"``, ``"yMax"``, ``"zMin"``, ``"zMax"``, to
``{"fix": "xyz", "t": (tx, ty, tz)}`` (each part optional); a face on the boundary that is not
listed is free (``elastic_brick_faces`` lists them).
"""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _GAUSS4, _grid, _rat
from .brick import _add, _anti, _at, _diff, _json, _points, _scale

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "elastic_brick_error_certificate",
    "elastic_brick_faces",
    "elastic_brick_fem",
    "elastic_isotropic",
]

FACES = ("xMin", "xMax", "yMin", "yMax", "zMin", "zMax")

# The corners of a brick (0 low, 1 high along each axis) and the derivatives of the Hermite
# degrees of freedom at a corner (0 or 1 along each axis).
_CORN = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
_DER = _CORN

# The traction across a face of each axis, as (part of σ in Voigt's order) per force direction.
_TRACTION = {0: (0, 5, 4), 1: (5, 1, 3), 2: (4, 3, 2)}


def elastic_isotropic(E, nu) -> list[list[Fraction]]:
    """The stiffness ``C`` of an isotropic material (Hooke's law), 6 × 6 in Voigt's notation:
    ``λ`` on the first three rows and columns plus ``2 μ`` on their diagonal, ``μ`` on the last
    three, with ``λ = E ν / ((1 + ν)(1 − 2ν))`` and ``μ = E / (2 (1 + ν))``. ``E`` is Young's
    modulus, ``ν`` Poisson's ratio (``-1 < ν < 1/2``)."""
    E, nu = Fraction(E), Fraction(nu)
    lam = E * nu / ((1 + nu) * (1 - 2 * nu))
    mu = E / (2 * (1 + nu))
    C = [[Fraction(0)] * 6 for _ in range(6)]
    for i in range(3):
        for j in range(3):
            C[i][j] = lam
        C[i][i] += 2 * mu
        C[3 + i][3 + i] = mu
    return C


def _bricks(x, y, z, bricks):
    if bricks is None:
        return [(i, j, k) for i in range(len(x) - 1) for j in range(len(y) - 1)
                for k in range(len(z) - 1)]
    return [tuple(b) for b in bricks]


def _next(cell, f):
    c = list(cell)
    c[f // 2] += 1 if f % 2 else -1
    return tuple(c)


def elastic_brick_faces(x, y, z, bricks=None) -> list[tuple[int, str, tuple]]:
    """The faces on the boundary of the solid: ``(n, face, (i, j, k))`` for brick ``n`` of
    ``bricks`` (all of the grid if left out) at grid indices ``(i, j, k)``."""
    cells = _bricks(x, y, z, bricks)
    inside = set(cells)
    return [(n, FACES[f], c) for n, c in enumerate(cells) for f in range(6)
            if _next(c, f) not in inside]


def _poly3(p):
    """A polynomial from a number, a dict or None (zero)."""
    if p is None:
        return {}
    if isinstance(p, dict):
        return {e: Fraction(c) for e, c in p.items() if c != 0}
    return {(0, 0, 0): Fraction(p)} if p != 0 else {}


def _value(p, pt):
    return sum((c * pt[0] ** e[0] * pt[1] ** e[1] * pt[2] ** e[2] for e, c in p.items()),
               Fraction(0))


def _evalf(p, pt):
    return sum(float(c) * pt[0] ** e[0] * pt[1] ** e[1] * pt[2] ** e[2] for e, c in p.items())


def _faces(cells, faces):
    """Every face on the boundary with its fixed parts and traction (free when not listed)."""
    inside = set(cells)
    given = {}
    for (n, face), v in (faces or {}).items():
        if face not in FACES:
            raise ValueError(f"face {face!r}: use one of {', '.join(FACES)}")
        f = FACES.index(face)
        if not 0 <= n < len(cells) or _next(cells[n], f) in inside:
            raise ValueError(f"({n}, {face!r}) is not a face on the boundary")
        given[(n, f)] = v
    out = {}
    for n, c in enumerate(cells):
        for f in range(6):
            if _next(c, f) in inside:
                continue
            v = given.get((n, f), {})
            fix = v.get("fix") or ""
            if any(ch not in "xyz" for ch in fix):
                raise ValueError(f"({n}, {FACES[f]!r}): fix must use the letters x, y, z")
            t = v.get("t") or (0, 0, 0)
            out[(n, f)] = (fix, [_poly3(q) for q in t])
    return out


def _box(x, y, z, cell):
    i, j, k = cell
    return ((Fraction(x[i]), Fraction(x[i + 1])), (Fraction(y[j]), Fraction(y[j + 1])),
            (Fraction(z[k]), Fraction(z[k + 1])))


def _face_points(box, f):
    """Gauss points ``(point, weight)`` on face ``f`` of a box (4 x 4)."""
    ax = f // 2
    o = [a for a in range(3) if a != ax]
    plane = float(box[ax][f % 2])
    (a0, a1), (b0, b1) = [(float(box[a][0]), float(box[a][1])) for a in o]
    out = []
    for s, ws in _GAUSS4:
        for t, wt in _GAUSS4:
            pt = [0.0, 0.0, 0.0]
            pt[ax] = plane
            pt[o[0]] = (a0 + a1) / 2 + s * (a1 - a0) / 2
            pt[o[1]] = (b0 + b1) / 2 + t * (b1 - b0) / 2
            out.append((pt, ws * wt * (a1 - a0) * (b1 - b0) / 4))
    return out


def _shape(box, pt):
    """The trilinear shape functions of the 8 corners at a point, and their gradients."""
    (x0, x1), (y0, y1), (z0, z1) = [(float(a), float(b)) for a, b in box]
    s = ((pt[0] - x0) / (x1 - x0), (pt[1] - y0) / (y1 - y0), (pt[2] - z0) / (z1 - z0))
    h = (x1 - x0, y1 - y0, z1 - z0)
    N, G = [], []
    for c in _CORN:
        L = [s[a] if c[a] else 1 - s[a] for a in range(3)]
        dL = [(1 if c[a] else -1) / h[a] for a in range(3)]
        N.append(L[0] * L[1] * L[2])
        G.append((dL[0] * L[1] * L[2], L[0] * dL[1] * L[2], L[0] * L[1] * dL[2]))
    return N, G


def _strain_rows(G):
    """The 6 × 24 matrix from the corner displacements to the strain."""
    import numpy as np
    B = np.zeros((6, 24))
    for m, (dx, dy, dz) in enumerate(G):
        B[0, 3 * m] = dx
        B[1, 3 * m + 1] = dy
        B[2, 3 * m + 2] = dz
        B[3, 3 * m + 1] = dz
        B[3, 3 * m + 2] = dy
        B[4, 3 * m] = dz
        B[4, 3 * m + 2] = dx
        B[5, 3 * m] = dy
        B[5, 3 * m + 1] = dx
    return B


def _nodes(cells):
    """A number for each grid node used by the bricks."""
    idx = {}
    for c in cells:
        for a, b, d in _CORN:
            idx.setdefault((c[0] + a, c[1] + b, c[2] + d), len(idx))
    return idx


def elastic_brick_fem(*, x, y, z, C, faces=None, bricks=None, b=(0, 0, 0), g=(0, 0, 0),
                      C_cells=None):
    """Trilinear finite elements for 3D linear elasticity: the displacement ``(u_x, u_y, u_z)``
    at each grid node used by the bricks, as a dict ``{(i, j, k): (ux, uy, uz)}``, in floats
    (not trusted). ``C`` is the stiffness (``elastic_isotropic``), the same in every brick
    unless ``C_cells`` gives one per brick; ``b = (b_x, b_y, b_z)`` the load per unit of volume;
    ``g = (g_x, g_y, g_z)`` the displacement where fixed; ``faces`` as in the module's
    description."""
    import numpy as np
    import scipy.sparse as sp
    import scipy.sparse.linalg as spl
    cells = _bricks(x, y, z, bricks)
    Cs = C_cells if C_cells is not None else [C] * len(cells)
    bs = [_poly3(q) for q in b]
    gs = [_poly3(q) for q in g]
    fc = _faces(cells, faces)
    idx = _nodes(cells)
    N = 3 * len(idx)
    rows, cols, vals = [], [], []
    F = np.zeros(N)
    for n, c in enumerate(cells):
        box = _box(x, y, z, c)
        Cf = np.array([[float(v) for v in row] for row in Cs[n]])
        dofs = [3 * idx[(c[0] + a, c[1] + bb, c[2] + d)] + r for a, bb, d in _CORN
                for r in range(3)]
        Ke = np.zeros((24, 24))
        for px, py, pz, w in _points(box):
            Nn, G = _shape(box, (px, py, pz))
            B = _strain_rows(G)
            Ke += w * B.T @ Cf @ B
            if any(bs):
                fb = [_evalf(q, (px, py, pz)) for q in bs]
                for m in range(8):
                    for r in range(3):
                        F[dofs[3 * m + r]] += w * Nn[m] * fb[r]
        rows += [d for d in dofs for _ in range(24)]
        cols += dofs * 24
        vals += list(Ke.ravel())
    K = sp.csr_matrix((vals, (rows, cols)), shape=(N, N))
    fixed = {}
    for (n, f), (fix, t) in fc.items():
        c = cells[n]
        box = _box(x, y, z, c)
        corners = [m for m, cc in enumerate(_CORN) if cc[f // 2] == f % 2]
        dofs = {m: [3 * idx[(c[0] + cc[0], c[1] + cc[1], c[2] + cc[2])] + r for r in range(3)]
                for m, cc in enumerate(_CORN)}
        for r in range(3):
            if "xyz"[r] in fix or not t[r]:
                continue
            for pt, w in _face_points(box, f):
                Nn, _ = _shape(box, pt)
                tv = _evalf(t[r], pt)
                for m in corners:
                    F[dofs[m][r]] += w * Nn[m] * tv
        for m in corners:
            node = tuple(c[a] + _CORN[m][a] for a in range(3))
            P = (Fraction(x[node[0]]), Fraction(y[node[1]]), Fraction(z[node[2]]))
            for r in range(3):
                if "xyz"[r] in fix:
                    fixed[dofs[m][r]] = float(_value(gs[r], P))
    free = np.array([d for d in range(N) if d not in fixed])
    U = np.zeros(N)
    for d, v in fixed.items():
        U[d] = v
    fx = np.array(sorted(fixed), dtype=int)
    rhs = F[free] - (K[free][:, fx] @ U[fx] if len(fx) else 0)
    U[free] = spl.spsolve(K[free][:, free].tocsc(), rhs)
    return {node: (U[3 * k], U[3 * k + 1], U[3 * k + 2]) for node, k in idx.items()}


# ---------------------------------------------------------------------------------------------
# Hermite polynomials
# ---------------------------------------------------------------------------------------------


def _herm1(t0, t1):
    """The four cubic Hermite polynomials on ``[t0, t1]`` (value at ``t0``, slope at ``t0``,
    value at ``t1``, slope at ``t1``), exactly, as lists of coefficients in ``t``."""
    h = t1 - t0
    # In s = (t - t0) / h.
    S = [[1, 0, -3, 2], [0, h, -2 * h, h], [0, 0, 3, -2], [0, 0, -h, h]]
    out = []
    for cs in S:
        p = [Fraction(0)] * 4
        for k, c in enumerate(cs):
            # c s^k = c (t - t0)^k / h^k
            for j in range(k + 1):
                p[j] += Fraction(c) * math.comb(k, j) * (-t0) ** (k - j) / h ** k
        out.append(p)
    return out


def _d1(p):
    return [p[k] * k for k in range(1, len(p))] + [Fraction(0)]


def _ev1(p, t):
    return sum((c * t ** k for k, c in enumerate(p)), Fraction(0))


def _herm_f(s, h):
    """Values, first and second derivatives of the four Hermite functions at ``s`` in [0, 1]
    on an interval of length ``h`` (floats)."""
    import numpy as np
    v = np.array([1 - 3 * s * s + 2 * s ** 3, h * (s - 2 * s * s + s ** 3), 3 * s * s - 2 * s ** 3,
                  h * (-s * s + s ** 3)])
    d1 = np.array([(-6 * s + 6 * s * s) / h, 1 - 4 * s + 3 * s * s, (6 * s - 6 * s * s) / h,
                   -2 * s + 3 * s * s])
    d2 = np.array([(-6 + 12 * s) / h ** 2, (-4 + 6 * s) / h, (6 - 12 * s) / h ** 2,
                   (-2 + 6 * s) / h])
    return v, d1, d2


# The second derivatives of (A, B, C) that make each part of σ, with their signs:
# part v -> [(function, (order along x, y, z), sign)].
_STRESS = {0: [(1, (0, 0, 2), 1), (2, (0, 2, 0), 1)], 1: [(2, (2, 0, 0), 1), (0, (0, 0, 2), 1)],
           2: [(0, (0, 2, 0), 1), (1, (2, 0, 0), 1)], 3: [(0, (0, 1, 1), -1)],
           4: [(1, (1, 0, 1), -1)], 5: [(2, (1, 1, 0), -1)]}


def _local(c, idx):
    """The global numbers of the 192 Hermite numbers of brick ``c``: function, corner,
    derivative."""
    out = []
    for fn in range(3):
        for a, b, d in _CORN:
            node = idx[(c[0] + a, c[1] + b, c[2] + d)]
            out += [24 * node + 8 * fn + q for q in range(8)]
    return out


def _basis_index(m, q):
    """The tensor index (along x, y, z) of corner ``m``, derivative ``q``."""
    return _BIDX[m][q]


_BIDX = [[tuple(2 * _CORN[m][a] + _DER[q][a] for a in range(3)) for q in range(8)]
         for m in range(8)]


def _stress_matrix(box, pts):
    """The stress at each point from the 192 local numbers: an array (points, 6, 192)."""
    import numpy as np
    h = [float(box[a][1] - box[a][0]) for a in range(3)]
    H = []
    for a in range(3):
        H.append([_herm_f((p[a] - float(box[a][0])) / h[a], h[a]) for p in pts])
    M = np.zeros((len(pts), 6, 192))
    for qi in range(len(pts)):
        for v, terms in _STRESS.items():
            for fn, order, sign in terms:
                for m in range(8):
                    for q in range(8):
                        ix = _basis_index(m, q)
                        val = (H[0][qi][order[0]][ix[0]] * H[1][qi][order[1]][ix[1]] *
                               H[2][qi][order[2]][ix[2]])
                        M[qi, v, 64 * fn + 8 * m + q] += sign * val
    return M


def _face_rows(box, f, H1):
    """The traction across face ``f`` of the brick (outer normal) from the 192 local numbers:
    for each force direction ``r``, a dict ``{(power, power): {local number: coefficient}}`` of
    polynomials in the two other coordinates (in order), exactly."""
    ax = f // 2
    sign = 1 if f % 2 else -1
    X = box[ax][f % 2]
    o = [a for a in range(3) if a != ax]
    rows = []
    for r in range(3):
        v = _TRACTION[ax][r]
        acc = {}
        for fn, order, sg in _STRESS[v]:
            for m in range(8):
                for q in range(8):
                    ix = _basis_index(m, q)
                    # Along the normal: the value of the derivative at the plane.
                    pn = H1[ax][ix[ax]]
                    for _ in range(order[ax]):
                        pn = _d1(pn)
                    cn = _ev1(pn, X)
                    if cn == 0:
                        continue
                    p0 = H1[o[0]][ix[o[0]]]
                    for _ in range(order[o[0]]):
                        p0 = _d1(p0)
                    p1 = H1[o[1]][ix[o[1]]]
                    for _ in range(order[o[1]]):
                        p1 = _d1(p1)
                    for i0, c0 in enumerate(p0):
                        if c0 == 0:
                            continue
                        for i1, c1 in enumerate(p1):
                            if c1 == 0:
                                continue
                            e = acc.setdefault((i0, i1), {})
                            ln = 64 * fn + 8 * m + q
                            e[ln] = e.get(ln, 0) + sign * sg * cn * c0 * c1
        rows.append(acc)
    return rows


def _on_face(p, f, box):
    """A polynomial in x, y, z on face ``f``: a dict ``{(power, power): coefficient}`` in the two
    other coordinates (in order)."""
    ax = f // 2
    q = _at(p, ax, box[ax][f % 2])
    o = [a for a in range(3) if a != ax]
    return {(e[o[0]], e[o[1]]): c for e, c in q.items()}


def _echelon(rows, rhs):
    """Row echelon form of sparse exact rows (each pivot is the smallest column of its row):
    ``{pivot: (row, rhs)}``; raises if the rows are inconsistent."""
    piv = {}
    for row, r in zip(rows, rhs):
        row = {c: v for c, v in row.items() if v != 0}
        while row:
            pc = min(row)
            if pc not in piv:
                break
            prow, pr = piv[pc]
            f = row[pc]
            for c, v in prow.items():
                row[c] = row.get(c, 0) - f * v
            r -= f * pr
            row = {c: v for c, v in row.items() if v != 0}
        if not row:
            if r != 0:
                return None
            continue
        pc = min(row)
        inv = 1 / row[pc]
        piv[pc] = ({c: v * inv for c, v in row.items()}, r * inv)
    return piv


def elastic_brick_error_certificate(*, x, y, z, C, U, faces=None, bricks=None, b=(0, 0, 0),
                                    g=(0, 0, 0), C_cells=None, tol=None, digits=12) -> dict:
    """An ``elastic-brick-error`` certificate for 3D linear elasticity on the bricks, with the
    trilinear finite element displacement ``U`` (``elastic_brick_fem`` gives it, a dict from grid
    nodes to ``(u_x, u_y, u_z)``).

    The balanced stress comes from Maxwell stress functions (see the module's description). Its
    limits: ``b`` must be the same polynomial in every brick, of degree at most 2; the tractions
    of degree at most 2; ``g`` of degree at most 1; and where two loaded faces meet, the loads
    must allow one stress there (else a ``ValueError`` says so).

    ``tol`` defaults to the bound found, rounded up. The checker proves that the energy of the
    error, ``Σ ∫ ε(u - u_h) · C ε(u - u_h)``, is at most ``tol²`` for every true displacement
    ``u``."""
    import numpy as np
    import scipy.sparse as sp
    import scipy.sparse.linalg as spl

    def fr(v):
        return _grid(float(v), 10 ** digits)
    cells = _bricks(x, y, z, bricks)
    n_b = len(cells)
    Cs = [[[Fraction(v) for v in row] for row in c]
          for c in (C_cells if C_cells is not None else [C] * n_b)]
    bs = [_poly3(q) for q in b]
    gs = [_poly3(q) for q in g]
    for p in bs:
        if p and max(sum(e) for e in p) > 2:
            raise ValueError("b: this producer needs a load of degree at most 2")
    for p in gs:
        if p and max(sum(e) for e in p) > 1:
            raise ValueError("g: this producer needs a displacement of degree at most 1")
    fc = _faces(cells, faces)
    for (n, f), (fix, t) in fc.items():
        for p in t:
            if p and max(sum(e) for e in p) > 2:
                raise ValueError(f"({n}, {FACES[f]!r}): tractions of degree at most 2")
    idx = _nodes(cells)
    boxes = [_box(x, y, z, c) for c in cells]
    # The displacement, exactly; held to g where fixed.
    Ue = {node: [fr(v) for v in U[node]] for node in idx}
    for (n, f), (fix, _) in fc.items():
        c = cells[n]
        for cc in _CORN:
            if cc[f // 2] != f % 2:
                continue
            node = (c[0] + cc[0], c[1] + cc[1], c[2] + cc[2])
            P = (Fraction(x[node[0]]), Fraction(y[node[1]]), Fraction(z[node[2]]))
            for r in range(3):
                if "xyz"[r] in fix:
                    Ue[node][r] = _value(gs[r], P)
    u_polys = []
    for c, box in zip(cells, boxes):
        L = []
        for a in range(3):
            t0, t1 = box[a]
            e1 = [0, 0, 0]
            e1[a] = 1
            L.append(({(0, 0, 0): t1 / (t1 - t0), tuple(e1): -1 / (t1 - t0)},
                      {(0, 0, 0): -t0 / (t1 - t0), tuple(e1): 1 / (t1 - t0)}))
        comps = [{}, {}, {}]
        for cc in _CORN:
            node = (c[0] + cc[0], c[1] + cc[1], c[2] + cc[2])
            Nn = {(0, 0, 0): Fraction(1)}
            for a in range(3):
                Nn = _mul3(Nn, L[a][cc[a]])
            for r in range(3):
                comps[r] = _add(comps[r], _scale(Ue[node][r], Nn))
        u_polys.append(comps)
    # The stress of the finite element solution, and the stress that carries b.
    sp_ = [_scale(-1, _anti(bs[0], 0, 0)) if bs[0] else {},
           _scale(-1, _anti(bs[1], 1, 0)) if bs[1] else {},
           _scale(-1, _anti(bs[2], 2, 0)) if bs[2] else {}, {}, {}, {}]
    # Constraints on the faces on the boundary, exactly.
    H1 = [[_herm1(Fraction(x[i]), Fraction(x[i + 1])) for i in range(len(x) - 1)],
          [_herm1(Fraction(y[j]), Fraction(y[j + 1])) for j in range(len(y) - 1)],
          [_herm1(Fraction(z[k]), Fraction(z[k + 1])) for k in range(len(z) - 1)]]
    rows, rhs = [], []
    for (n, f), (fix, t) in sorted(fc.items()):
        c = cells[n]
        box = boxes[n]
        Hb = [H1[a][c[a]] for a in range(3)]
        loc = _local(c, idx)
        tr = _face_rows(box, f, Hb)
        ax = f // 2
        sign = 1 if f % 2 else -1
        for r in range(3):
            if "xyz"[r] in fix:
                continue
            target = _on_face(t[r], f, box)
            pv = _on_face(sp_[_TRACTION[ax][r]], f, box)
            for e, cf in pv.items():
                target[e] = target.get(e, 0) - sign * cf
            keys = set(tr[r]) | {e for e, v in target.items() if v != 0}
            for e in sorted(keys):
                row = {}
                for ln, v in tr[r].get(e, {}).items():
                    row[loc[ln]] = row.get(loc[ln], 0) + v
                rows.append(row)
                rhs.append(target.get(e, Fraction(0)))
    piv = _echelon(rows, rhs)
    if piv is None:
        raise ValueError("the loads on the boundary do not allow a continuous balanced stress "
                         "(where two loaded faces meet, the loads ask for two different "
                         "stresses; or the loads do not balance)")
    n_dof = 24 * len(idx)
    # The fit, with the independent constraints (floats).
    G_r, G_c, G_v = [], [], []
    rg = np.zeros(n_dof)
    cache = {}
    for n, (c, box) in enumerate(zip(cells, boxes)):
        S = np.linalg.inv(np.array([[float(v) for v in row] for row in Cs[n]]))
        Cf = np.array([[float(v) for v in row] for row in Cs[n]])
        pts = _points(box)
        P = [(p[0], p[1], p[2]) for p in pts]
        w = np.array([p[3] for p in pts])
        # Bricks of the same size and material share these matrices.
        key = (tuple(b1 - b0 for b0, b1 in box), tuple(map(tuple, Cs[n])))
        if key not in cache:
            M = _stress_matrix(box, P)
            SM = np.einsum("ij,qjb->qib", S, M)
            cache[key] = (M, SM, np.tensordot(M * w[:, None, None], SM, axes=([0, 1], [0, 1])))
        M, SM, Ge = cache[key]
        tgt = np.zeros((len(P), 6))
        for qi, pt in enumerate(P):
            _, G = _shape(box, pt)
            ue = np.array([float(U[(c[0] + cc[0], c[1] + cc[1], c[2] + cc[2])][r])
                           for cc in _CORN for r in range(3)])
            tgt[qi] = Cf @ (_strain_rows(G) @ ue) - np.array([_evalf(q, pt) for q in sp_])
        re = np.einsum("qib,qi->b", SM, tgt * w[:, None])
        loc = _local(c, idx)
        G_r += [d for d in loc for _ in range(192)]
        G_c += loc * 192
        G_v += list(Ge.ravel())
        np.add.at(rg, loc, re)
    G = sp.csr_matrix((G_v, (G_r, G_c)), shape=(n_dof, n_dof))
    pcs = sorted(piv)
    Cm = sp.csr_matrix(([float(v) for pc in pcs for v in piv[pc][0].values()],
                        ([i for i, pc in enumerate(pcs) for _ in piv[pc][0]],
                         [c for pc in pcs for c in piv[pc][0]])), shape=(len(pcs), n_dof))
    cb = np.array([float(piv[pc][1]) for pc in pcs])
    # A small weight on the numbers themselves picks one of the many stress functions that
    # give the same stress; the system is solved once and refined.
    reg = 1e-8 * max(abs(G.diagonal()).max(), 1e-300)
    K = sp.bmat([[G + reg * sp.eye(n_dof), Cm.T], [Cm, None]]).tocsc() if len(pcs) else \
        (G + reg * sp.eye(n_dof)).tocsc()
    rhs_k = np.concatenate([rg, cb]) if len(pcs) else rg
    lu = spl.splu(K)
    sol = lu.solve(rhs_k)
    for _ in range(4):
        sol += lu.solve(rhs_k - K @ sol)
    dq = [fr(v) for v in sol[:n_dof]]
    for pc in reversed(pcs):
        row, r = piv[pc]
        dq[pc] = r - sum(v * dq[c] for c, v in row.items() if c != pc)
    # The stress in each brick, exactly.
    s_polys = []
    for n, (c, box) in enumerate(zip(cells, boxes)):
        Hb = [H1[a][c[a]] for a in range(3)]
        loc = _local(c, idx)
        phis = []
        for fn in range(3):
            T = {}
            for m in range(8):
                for q in range(8):
                    d = dq[loc[64 * fn + 8 * m + q]]
                    if d == 0:
                        continue
                    ix = _basis_index(m, q)
                    px, py, pz = Hb[0][ix[0]], Hb[1][ix[1]], Hb[2][ix[2]]
                    for i, cx in enumerate(px):
                        if cx == 0:
                            continue
                        for j, cy in enumerate(py):
                            if cy == 0:
                                continue
                            for k, cz in enumerate(pz):
                                if cz:
                                    T[(i, j, k)] = T.get((i, j, k), 0) + d * cx * cy * cz
            phis.append({e: v for e, v in T.items() if v != 0})
        sig = []
        for v in range(6):
            acc = dict(sp_[v])
            for fn, order, sgn in _STRESS[v]:
                p = phis[fn]
                for a in range(3):
                    for _ in range(order[a]):
                        p = _diff(p, a)
                acc = _add(acc, p, sgn)
            sig.append(acc)
        s_polys.append(sig)
    if tol is None:
        eta2 = 0.0
        for n, (c, box) in enumerate(zip(cells, boxes)):
            S = np.linalg.inv(np.array([[float(v) for v in row] for row in Cs[n]]))
            Cf = np.array([[float(v) for v in row] for row in Cs[n]])
            for px, py, pz, w in _points(box):
                pt = (px, py, pz)
                _, G = _shape(box, pt)
                ue = np.array([float(Ue[(c[0] + cc[0], c[1] + cc[1], c[2] + cc[2])][r])
                               for cc in _CORN for r in range(3)])
                tau = np.array([_evalf(q, pt) for q in s_polys[n]]) - Cf @ (_strain_rows(G) @ ue)
                eta2 += w * float(tau @ S @ tau)
        tol = Fraction(math.sqrt(eta2) * (1 + 1e-6) + 1e-12).limit_denominator(10 ** 12)
    cert = {"kind": "elastic-brick-error",
            "x": [_rat(Fraction(v)) for v in x], "y": [_rat(Fraction(v)) for v in y],
            "z": [_rat(Fraction(v)) for v in z],
            "bricks": [list(c) for c in cells],
            "u": [[_json(p) for p in comps] for comps in u_polys],
            "s": [[_json(p) for p in sig] for sig in s_polys],
            "faces": [], "tol": _rat(Fraction(tol))}
    if all(c == Cs[0] for c in Cs):
        cert["C"] = [[_rat(v) for v in row] for row in Cs[0]]
    else:
        cert["CCells"] = [[[_rat(v) for v in row] for row in c] for c in Cs]
    if any(bs):
        cert["b"] = [_json(p) for p in bs]
    if any(gs):
        cert["g"] = [_json(p) for p in gs]
    for (n, f), (fix, t) in sorted(fc.items()):
        e = {"brick": n, "face": FACES[f]}
        if fix:
            e["fix"] = fix
        if any(t[r] for r in range(3) if "xyz"[r] not in fix):
            e["t"] = [_json(t[r]) if "xyz"[r] not in fix else [] for r in range(3)]
        cert["faces"].append(e)
    return cert


def _mul3(p, q):
    out = {}
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            e = (e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2])
            out[e] = out.get(e, 0) + c1 * c2
    return {e: c for e, c in out.items() if c != 0}
