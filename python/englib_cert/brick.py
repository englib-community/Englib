"""Finite elements on a solid made of bricks, and the ``brick-error`` certificate.

The model: ``-a (u_xx + u_yy + u_zz) + c u = f`` in a solid built from the bricks of a grid.
``brick_fem`` solves it with trilinear elements (floats, not trusted). ``brick_error_certificate``
turns its answer into a certificate: the solution as exact polynomials, and a balanced flux.
The Lean checker then proves a bound on the energy of the error (``Englib.Core.FiniteElement.Brick``).

A polynomial is kept here as a dict ``{(i, j, k): coefficient}`` for ``x^i y^j z^k``. In JSON it is
a list over the powers of ``x``; entry ``i`` is a list of rows, and row ``j`` holds the
coefficients of ``x^i y^j z^0, x^i y^j z^1, …``.
"""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _GAUSS4, _frac, _rat, _solve

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "brick_error_certificate",
    "brick_eta2",
    "brick_fem",
]

FACES = ("xMin", "xMax", "yMin", "yMax", "zMin", "zMax")

# ---------------------------------------------------------------------------------------------
# Polynomials in x, y, z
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
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            e = (e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2])
            out[e] = out.get(e, 0) + c1 * c2
    return {e: c for e, c in out.items() if c != 0}


def _diff(p, ax):
    """The derivative along axis ``ax`` (0, 1, 2 for x, y, z)."""
    out = {}
    for e, c in p.items():
        if e[ax]:
            f = list(e)
            f[ax] -= 1
            out[tuple(f)] = out.get(tuple(f), 0) + c * e[ax]
    return out


def _at(p, ax, t):
    """``p`` with coordinate ``ax`` set to ``t`` (a polynomial in the other two)."""
    out = {}
    for e, c in p.items():
        f = list(e)
        f[ax] = 0
        out[tuple(f)] = out.get(tuple(f), 0) + c * Fraction(t) ** e[ax]
    return {e: c for e, c in out.items() if c != 0}


def _anti(p, ax, t0):
    """The antiderivative along ``ax`` that is 0 at coordinate ``t0``."""
    out = {}
    for e, c in p.items():
        f = list(e)
        f[ax] += 1
        out[tuple(f)] = out.get(tuple(f), 0) + Fraction(c) / f[ax]
    return _add(out, _at(out, ax, t0), -1)


def _lin(ax, a0, a1):
    """``a0 + a1 t`` along axis ``ax``."""
    e = [0, 0, 0]
    e[ax] = 1
    return _add({(0, 0, 0): a0}, {tuple(e): a1})


def _integral(p, box):
    """The exact integral over ``box = ((x0, x1), (y0, y1), (z0, z1))``."""
    tot = Fraction(0)
    for e, c in p.items():
        term = Fraction(c)
        for ax in range(3):
            t0, t1 = box[ax]
            term *= (Fraction(t1) ** (e[ax] + 1) - Fraction(t0) ** (e[ax] + 1)) / (e[ax] + 1)
        tot += term
    return tot


def _evalf(p, pt):
    return sum(float(c) * pt[0] ** e[0] * pt[1] ** e[1] * pt[2] ** e[2] for e, c in p.items())


def _json(p):
    """The JSON form (nested lists of ``{num, den}``)."""
    if not p:
        return []
    n = [max(e[ax] for e in p) + 1 for ax in range(3)]
    out = []
    for i in range(n[0]):
        rows = []
        for j in range(n[1]):
            row = [p.get((i, j, k), 0) for k in range(n[2])]
            while row and row[-1] == 0:
                row.pop()
            rows.append([_rat(c) for c in row])
        while rows and not rows[-1]:
            rows.pop()
        out.append(rows)
    while out and not out[-1]:
        out.pop()
    return out


def _from_json(p):
    """A polynomial from the nested lists (numbers or fractions)."""
    out = {}
    for i, rows in enumerate(p or []):
        for j, row in enumerate(rows):
            for k, c in enumerate(row):
                v = Fraction(c["num"], c["den"]) if isinstance(c, dict) else c
                if v != 0:
                    out[(i, j, k)] = v
    return out


def _points(box, n=_GAUSS4):
    """Gauss points ``(x, y, z, weight)`` in a brick (4 x 4 x 4)."""
    (x0, x1), (y0, y1), (z0, z1) = [(float(a), float(b)) for a, b in box]
    out = []
    for s, ws in n:
        for t, wt in n:
            for r, wr in n:
                out.append(((x0 + x1) / 2 + s * (x1 - x0) / 2, (y0 + y1) / 2 + t * (y1 - y0) / 2,
                            (z0 + z1) / 2 + r * (z1 - z0) / 2,
                            ws * wt * wr * (x1 - x0) * (y1 - y0) * (z1 - z0) / 8))
    return out

# ---------------------------------------------------------------------------------------------
# The shape of the solid
# ---------------------------------------------------------------------------------------------


def _table(t, i, j, k):
    return bool(t(i, j, k)) if callable(t) else bool(t[i][j][k])


def _shape(N, M, K, cells=None, insulated=(), insulated_x=None, insulated_y=None,
           insulated_z=None):
    """``inside[(i, j, k)]``: brick (i, j, k) is part of the solid. ``ins[f]`` for a face
    ``f = (axis, i, j, k)``: the face on the plane ``x = x[i]`` (axis 0), ``y = y[j]`` (axis 1)
    or ``z = z[k]`` (axis 2) is insulated. Faces come from tables (or functions of
    ``(i, j, k)``) when given, else from the names in ``insulated``."""
    names = set(insulated)
    if not names <= set(FACES):
        raise ValueError(f"insulated: unknown face in {sorted(names)} (use {', '.join(FACES)})")
    size = (N, M, K)
    inside = {(i, j, k): True if cells is None else _table(cells, i, j, k)
              for i in range(N) for j in range(M) for k in range(K)}
    tables = (insulated_x, insulated_y, insulated_z)
    ins = {}
    for ax in range(3):
        lo, hi = FACES[2 * ax], FACES[2 * ax + 1]
        rng = [range(n + 1) if a == ax else range(n) for a, n in enumerate(size)]
        for i in rng[0]:
            for j in rng[1]:
                for k in rng[2]:
                    t = (i, j, k)[ax]
                    ins[(ax, i, j, k)] = (_table(tables[ax], i, j, k) if tables[ax] is not None
                                          else (t == 0 and lo in names) or
                                          (t == size[ax] and hi in names))
    return inside, ins


def _faces_of(i, j, k):
    """The six faces of brick (i, j, k), each with the sign of its outward normal."""
    out = []
    for ax in range(3):
        for d, sg in ((1, 1), (0, -1)):
            e = [i, j, k]
            e[ax] += d
            out.append(((ax, *e), sg))
    return out


def _neighbour(b, f):
    """The brick on the other side of face ``f`` of brick ``b``."""
    ax = f[0]
    e = list(b)
    e[ax] = e[ax] + 1 if f[1 + ax] == b[ax] + 1 else e[ax] - 1
    return tuple(e)


def _boundary(N, M, K, inside):
    """The faces on the boundary of the solid, each with its brick in the solid."""
    def isin(b):
        return all(0 <= b[a] < n for a, n in enumerate((N, M, K))) and inside[b]
    out = {}
    for b in inside:
        if not inside[b]:
            continue
        for f, _ in _faces_of(*b):
            if not isin(_neighbour(b, f)):
                out[f] = b
    return out


def _corners(b):
    i, j, k = b
    return [(i + a, j + c, k + d) for a in (0, 1) for c in (0, 1) for d in (0, 1)]


def _face_nodes(f):
    ax, i, j, k = f
    out = []
    for a in (0, 1):
        for c in (0, 1):
            e = [i, j, k]
            others = [x for x in range(3) if x != ax]
            e[others[0]] += a
            e[others[1]] += c
            out.append(tuple(e))
    return out


def _per_brick(value, table, keys):
    return {b: (value if table is None else table[b[0]][b[1]][b[2]]) for b in keys}

# ---------------------------------------------------------------------------------------------
# The finite element solution
# ---------------------------------------------------------------------------------------------


def brick_fem(*, a, f, x, y, z, g=None, insulated=(), c=0, a_cells=None, c_cells=None,
              f_cells=None, cells=None, insulated_x=None, insulated_y=None, insulated_z=None):
    """Trilinear finite elements for ``-a (u_xx + u_yy + u_zz) + c u = f`` on the grid ``x`` by
    ``y`` by ``z``. ``f`` and ``g`` are polynomials in the JSON layout (``f[i][j][k]`` is the
    coefficient of ``x^i y^j z^k``; a number for a constant). The outer faces named in
    ``insulated`` (``"xMin"``, ``"xMax"``, ``"yMin"``, ``"yMax"``, ``"zMin"``, ``"zMax"``) have no
    flow across them; the others are held at ``u = g`` (0 if left out). ``a_cells[i][j][k]`` and
    ``c_cells`` give per-brick values, and ``f_cells[i][j][k]`` a per-brick load; ``cells[i][j][k]`` says which bricks are part of the solid,
    and ``insulated_x`` / ``_y`` / ``_z`` which faces are insulated (tables or functions of
    ``(i, j, k)``). Returns the node values ``U[i][j][k]`` as floats (None outside the solid)."""
    N, M, K = len(x) - 1, len(y) - 1, len(z) - 1
    inside, ins = _shape(N, M, K, cells, insulated, insulated_x, insulated_y, insulated_z)
    bnd = _boundary(N, M, K, inside)
    if all(ins[s] for s in bnd):
        raise ValueError("at least one face on the boundary must be held")
    keys = list(inside)
    A_c, C_c = _per_brick(a, a_cells, keys), _per_brick(c, c_cells, keys)
    F_c = {b: _poly(v) for b, v in _per_brick(f, f_cells, keys).items()}
    gp = _poly(g)
    held = {}
    for s in bnd:
        if not ins[s]:
            for nd in _face_nodes(s):
                held[nd] = _evalf(gp, (float(x[nd[0]]), float(y[nd[1]]), float(z[nd[2]])))
    idx = {}
    for b in keys:
        if inside[b]:
            for nd in _corners(b):
                if nd not in held and nd not in idx:
                    idx[nd] = len(idx)
    n = len(idx)
    Kmat = [[0.0] * n for _ in range(n)]
    F = [0.0] * n
    for b in keys:
        if not inside[b]:
            continue
        i, j, k = b
        lo = (float(x[i]), float(y[j]), float(z[k]))
        h = (float(x[i + 1]) - lo[0], float(y[j + 1]) - lo[1], float(z[k + 1]) - lo[2])
        ab, cb = float(A_c[b]), float(C_c[b])
        box = ((x[i], x[i + 1]), (y[j], y[j + 1]), (z[k], z[k + 1]))
        for px, py, pz, w in _points(box):
            s = ((px - lo[0]) / h[0], (py - lo[1]) / h[1], (pz - lo[2]) / h[2])
            phi, grad = {}, {}
            for d in _corners((0, 0, 0)):
                l = [s[a_] if d[a_] else 1 - s[a_] for a_ in range(3)]
                dl = [(1 if d[a_] else -1) / h[a_] for a_ in range(3)]
                phi[d] = l[0] * l[1] * l[2]
                grad[d] = (dl[0] * l[1] * l[2], l[0] * dl[1] * l[2], l[0] * l[1] * dl[2])
            fv = _evalf(F_c[b], (px, py, pz))
            for dA in phi:
                ra = idx.get((i + dA[0], j + dA[1], k + dA[2]))
                if ra is None:
                    continue
                F[ra] += w * fv * phi[dA]
                for dB in phi:
                    kab = w * (ab * sum(grad[dA][t] * grad[dB][t] for t in range(3)) +
                               cb * phi[dA] * phi[dB])
                    node = (i + dB[0], j + dB[1], k + dB[2])
                    if node in idx:
                        Kmat[ra][idx[node]] += kab
                    else:
                        F[ra] -= kab * held[node]
    sol = _solve(Kmat, F) if n else []
    return [[[sol[idx[(i, j, k)]] if (i, j, k) in idx else held.get((i, j, k))
              for k in range(K + 1)] for j in range(M + 1)] for i in range(N + 1)]


def _poly(p):
    """A polynomial from a number, nested lists, or None (zero)."""
    if p is None:
        return {}
    if isinstance(p, (int, float, Fraction)):
        return {(0, 0, 0): p} if p else {}
    return _from_json(p)

# ---------------------------------------------------------------------------------------------
# The certificate
# ---------------------------------------------------------------------------------------------


def _bubbles(box):
    """Flux fields with no divergence and no flow across any face of the brick: the curls of
    ``b(s) b(t) m`` along each axis, ``b(t) = (t − t0)(t1 − t)``, ``m`` in ``1, x, y, z``."""
    b = [_mul(_lin(ax, -Fraction(box[ax][0]), 1), _lin(ax, Fraction(box[ax][1]), -1))
         for ax in range(3)]
    ms = [{(0, 0, 0): 1}, {(1, 0, 0): 1}, {(0, 1, 0): 1}, {(0, 0, 1): 1}]
    out = []
    for ax in range(3):
        u, v = [t for t in range(3) if t != ax]
        for m in ms:
            psi = _mul(_mul(b[u], b[v]), m)
            # curl of psi e_ax: component u gets ∂psi/∂v, component v gets −∂psi/∂u (up to the
            # orientation, which does not matter here).
            fld = [{}, {}, {}]
            fld[u] = _diff(psi, v)
            fld[v] = _scale(-1, _diff(psi, u))
            out.append(fld)
    return out


def brick_eta2(a, boxes, uh, s) -> float:
    """``η² = Σ ∫ |σ − a ∇u_h|² / a`` (floats, by Gauss points; the checker computes it
    exactly). ``a``, ``boxes``, ``uh`` and ``s`` (three polynomials) are dicts per brick."""
    tot = 0.0
    for b, p in uh.items():
        t = [_add(s[b][ax], _diff(p, ax), -a[b]) for ax in range(3)]
        for px, py, pz, w in _points(boxes[b]):
            tot += w * sum(_evalf(q, (px, py, pz)) ** 2 for q in t) / float(a[b])
    return tot


def brick_error_certificate(*, a, f, x, y, z, U, g=None, insulated=(), c=0, tol=None,
                            digits=12, a_cells=None, c_cells=None, f_cells=None, cells=None,
                            insulated_x=None,
                            insulated_y=None, insulated_z=None) -> dict:
    """A ``brick-error`` certificate for ``-a Δu + c u = f`` on the grid ``x`` by ``y`` by ``z``,
    with the trilinear finite element solution of node values ``U[i][j][k]`` (``brick_fem`` gives
    them). The arguments are those of ``brick_fem``. On each held face, ``g`` must be bilinear
    (trilinear elements match nothing else exactly); a constant or a linear ``g`` is fine.

    The balanced flux is built brick by brick:

    1. One number per face: how much flows across it. These are chosen close to the flow of
       ``u_h`` (least squares) so that every brick is balanced, and made exact along a spanning
       tree of the bricks.
    2. In each brick, a flux with exactly these flows across its faces and the right divergence.
    3. In each brick, fields with no divergence and no flow across the faces, fitted by least
       squares to bring the flux closer to ``a ∇u_h``.

    ``tol`` defaults to the bound found, rounded up. The checker proves that the energy of the
    error, ``Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)`` over the bricks, is at most ``tol²`` for every
    exact solution ``u``."""
    def fr(v):
        return _frac(v, 10 ** digits)
    N, M, K = len(x) - 1, len(y) - 1, len(z) - 1
    custom = (cells is not None or insulated_x is not None or insulated_y is not None or
              insulated_z is not None)
    inside, ins = _shape(N, M, K, cells, insulated, insulated_x, insulated_y, insulated_z)
    bricks = [b for b in inside if inside[b]]
    if not bricks:
        raise ValueError("cells: no brick is part of the solid")
    bnd = _boundary(N, M, K, inside)

    def insulated_face(s):
        return s in bnd and ins[s]
    if all(insulated_face(s) for s in bnd):
        raise ValueError("at least one face on the boundary must be held")
    grid = ([fr(v) for v in x], [fr(v) for v in y], [fr(v) for v in z])
    A_raw, C_raw = _per_brick(a, a_cells, list(inside)), _per_brick(c, c_cells, list(inside))
    A_c = {b: fr(A_raw[b]) for b in bricks}
    C_c = {b: fr(C_raw[b]) for b in bricks}
    fp = {e: fr(v) for e, v in _poly(f).items()}
    F_raw = _per_brick(f, f_cells, list(inside))
    F_c = {b: {e: fr(v) for e, v in _poly(F_raw[b]).items()} for b in bricks}
    gp = {e: fr(v) for e, v in _poly(g).items()}
    boxes = {b: tuple((grid[ax][b[ax]], grid[ax][b[ax] + 1]) for ax in range(3)) for b in bricks}

    def point(nd):
        return tuple(grid[ax][nd[ax]] for ax in range(3))

    def value_at(p, pt):
        return sum((cf * pt[0] ** e[0] * pt[1] ** e[1] * pt[2] ** e[2] for e, cf in p.items()),
                   Fraction(0))
    held_nodes = set()
    for s in bnd:
        if not insulated_face(s):
            held_nodes.update(_face_nodes(s))
    Uq = {}
    for b in bricks:
        for nd in _corners(b):
            Uq[nd] = value_at(gp, point(nd)) if nd in held_nodes else fr(U[nd[0]][nd[1]][nd[2]])
    # The finite element solution in each brick, exactly.
    uh = {}
    for b in bricks:
        p = {}
        for d in _corners((0, 0, 0)):
            basis = {(0, 0, 0): Fraction(1)}
            for ax in range(3):
                t0, t1 = boxes[b][ax]
                lag = (_lin(ax, -t0 / (t1 - t0), 1 / (t1 - t0)) if d[ax]
                       else _lin(ax, t1 / (t1 - t0), -1 / (t1 - t0)))
                basis = _mul(basis, lag)
            p = _add(p, _scale(Uq[(b[0] + d[0], b[1] + d[1], b[2] + d[2])], basis))
        uh[b] = p
    for s in bnd:
        if not insulated_face(s):
            b = bnd[s]
            ax = s[0]
            t = grid[ax][s[1 + ax]]
            if _add(_at(uh[b], ax, t), _at(gp, ax, t), -1):
                raise ValueError(f"g must be bilinear on the held face {s}")
    rhs = {b: _add(_scale(C_c[b], uh[b]), F_c[b], -1) for b in bricks}
    load = {b: _integral(rhs[b], boxes[b]) for b in bricks}

    def area(b, ax):
        h = [boxes[b][t][1] - boxes[b][t][0] for t in range(3)]
        return h[(ax + 1) % 3] * h[(ax + 2) % 3]

    # 1. The flow density across each face. A brick gains Σ sign · density · area; it must
    # equal its load.
    free = {}
    for b in bricks:
        for s, _ in _faces_of(*b):
            if not insulated_face(s) and s not in free:
                free[s] = len(free)
    target = [0.0] * len(free)
    count = [0] * len(free)
    for b in bricks:
        mid = [float(boxes[b][t][0] + boxes[b][t][1]) / 2 for t in range(3)]
        for s, _ in _faces_of(*b):
            if s in free:
                ax = s[0]
                pt = list(mid)
                pt[ax] = float(grid[ax][s[1 + ax]])
                target[free[s]] += float(A_c[b]) * _evalf(_diff(uh[b], ax), pt)
                count[free[s]] += 1
    target = [t / max(n_, 1) for t, n_ in zip(target, count)]
    # Spanning trees of the bricks, grown from the bricks with a held face.
    parent, order = {}, []
    for b in bricks:
        for s, _ in _faces_of(*b):
            if s in free and s in bnd and b not in parent:
                parent[b] = (s, None)
                order.append(b)
    for b in order:                             # breadth first; `order` grows as we go
        for s, _ in _faces_of(*b):
            if s in free and s not in bnd:
                nb = _neighbour(b, s)
                if nb not in parent:
                    parent[nb] = (s, b)
                    order.append(nb)
    for b in bricks:
        if b not in parent:
            raise ValueError(f"brick {b}: this part of the solid has no held face, so the "
                             "solution is not fixed")
    # Least squares: the densities closest to the target (weighted by area) that balance every
    # brick, in floating point.
    bid = {b: n_ for n_, b in enumerate(bricks)}
    nb_ = len(bricks)
    L = [[0.0] * nb_ for _ in range(nb_)]
    res = [float(load[b]) for b in bricks]
    col = {}
    for b in bricks:
        for s, sg in _faces_of(*b):
            if s in free:
                ar = float(area(b, s[0]))
                col.setdefault(s, []).append((bid[b], sg * ar))
                res[bid[b]] -= sg * ar * target[free[s]]
    for s, entries in col.items():
        ar = abs(entries[0][1])
        for r1, b1 in entries:
            for r2, b2 in entries:
                L[r1][r2] += b1 * b2 / ar
    lam = _solve(L, res)
    flow = {s: fr(target[free[s]] + sum(cf * lam[r] for r, cf in col[s]) / abs(col[s][0][1]))
            for s in free}
    # Make the balance exact: push each brick's leftover load down its tree to a held face.
    left = {b: load[b] - sum(sg * area(b, s[0]) * flow[s] for s, sg in _faces_of(*b) if s in free)
            for b in bricks}
    for b in reversed(order):
        s, p = parent[b]
        sg = next(sg for t, sg in _faces_of(*b) if t == s)
        d = left[b] / (sg * area(b, s[0]))
        flow[s] += d
        left[b] = Fraction(0)
        if p is not None:
            sgp = next(sg2 for t, sg2 in _faces_of(*p) if t == s)
            left[p] -= sgp * area(p, s[0]) * d

    # 2. In each brick: a part linear in each direction with these face densities, plus a part
    # with divergence rhs − mean and no flow across any face (nested antiderivatives).
    sig = {}
    for b in bricks:
        bx = boxes[b]
        h = [bx[t][1] - bx[t][0] for t in range(3)]
        r0 = _add(rhs[b], {(0, 0, 0): load[b] / (h[0] * h[1] * h[2])}, -1)
        Rz = _anti(r0, 2, bx[2][0])
        ry = _scale(1 / h[2], _at(Rz, 2, bx[2][1]))              # mean over z
        Ry = _anti(ry, 1, bx[1][0])
        rx = _scale(1 / h[1], _at(Ry, 1, bx[1][1]))              # mean over y and z
        parts = [_anti(rx, 0, bx[0][0]), _add(Ry, _mul(rx, _lin(1, -bx[1][0], 1)), -1),
                 _add(Rz, _mul(ry, _lin(2, -bx[2][0], 1)), -1)]
        s3 = []
        for ax in range(3):
            lo_face, hi_face = [ax, *b], [ax, *b]
            hi_face[1 + ax] += 1
            lo = flow.get(tuple(lo_face), Fraction(0))
            hi = flow.get(tuple(hi_face), Fraction(0))
            slope = (hi - lo) / h[ax]
            s3.append(_add(parts[ax], _lin(ax, lo - slope * bx[ax][0], slope)))
        sig[b] = s3

    # 3. Bring each brick's flux closer to a ∇u_h with fields that change neither.
    out_s = {}
    for b in bricks:
        bub = _bubbles(boxes[b])
        nbub = len(bub)
        G = [[0.0] * nbub for _ in range(nbub)]
        r = [0.0] * nbub
        grad = [_diff(uh[b], ax) for ax in range(3)]
        for px, py, pz, w in _points(boxes[b]):
            pt = (px, py, pz)
            gap = [float(A_c[b]) * _evalf(grad[ax], pt) - _evalf(sig[b][ax], pt)
                   for ax in range(3)]
            vals = [[_evalf(fld[ax], pt) for ax in range(3)] for fld in bub]
            for k1 in range(nbub):
                r[k1] += w * sum(vals[k1][ax] * gap[ax] for ax in range(3))
                for k2 in range(nbub):
                    G[k1][k2] += w * sum(vals[k1][ax] * vals[k2][ax] for ax in range(3))
        ridge = 1e-12 * max(G[k][k] for k in range(nbub))
        for k1 in range(nbub):
            G[k1][k1] += ridge
        cf = _solve(G, r)
        s3 = sig[b]
        for k1 in range(nbub):
            q = fr(cf[k1])
            s3 = [_add(s3[ax], _scale(q, bub[k1][ax])) for ax in range(3)]
        out_s[b] = s3
    eta2 = brick_eta2(A_c, boxes, uh, out_s)
    if tol is None:
        tol = Fraction(math.ceil(math.sqrt(eta2) * 1.0001 * 10 ** 9), 10 ** 9)

    def per(D, ax=None):
        return [[[(_json(D[(i, j, k)] if ax is None else D[(i, j, k)][ax])
                   if (i, j, k) in D else []) for k in range(K)] for j in range(M)]
                for i in range(N)]
    out = {"kind": "brick-error", "a": _rat(A_c[bricks[0]]), "f": _json(fp),
           "x": [_rat(v) for v in grid[0]], "y": [_rat(v) for v in grid[1]],
           "z": [_rat(v) for v in grid[2]], "uh": per(uh), "sx": per(out_s, 0),
           "sy": per(out_s, 1), "sz": per(out_s, 2), "tol": _rat(fr(tol))}
    if any(C_c.values()):
        if c_cells is None:
            out["c"] = _rat(C_c[bricks[0]])
        else:
            out["cCells"] = [[[_rat(C_c.get((i, j, k), 0)) for k in range(K)] for j in range(M)]
                             for i in range(N)]
    if f_cells is not None:
        out["fCells"] = [[[_json(F_c.get((i, j, k), {})) for k in range(K)] for j in range(M)]
                         for i in range(N)]
    if a_cells is not None:
        out["aCells"] = [[[_rat(A_c.get((i, j, k), 1)) for k in range(K)] for j in range(M)]
                         for i in range(N)]
    if gp:
        out["g"] = _json(gp)
    names = [nm for nm in FACES if nm in set(insulated)]
    if names and not custom:
        out["insulated"] = names
    if custom:
        out["cells"] = [[[inside[(i, j, k)] for k in range(K)] for j in range(M)]
                        for i in range(N)]
        size = (N, M, K)
        for ax, key in enumerate(("insulatedX", "insulatedY", "insulatedZ")):
            rng = [range(n + 1) if t == ax else range(n) for t, n in enumerate(size)]
            out[key] = [[[ins[(ax, i, j, k)] for k in rng[2]] for j in rng[1]] for i in rng[0]]
    return out


def brick_energy(cert) -> float:
    """The size of the computed solution in a ``brick-error`` certificate, in the same measure
    as the error: ``Σ ∫ (a |∇u_h|² + c u_h²)`` over the bricks (floats, by Gauss points; not
    checked by Lean). Its square root is what ``tol`` is compared with."""
    N, M, K = len(cert["x"]) - 1, len(cert["y"]) - 1, len(cert["z"]) - 1
    grid = [[float(F_["num"]) / F_["den"] for F_ in cert[t]] for t in ("x", "y", "z")]
    inside = cert.get("cells")

    def num(key, one, i, j, k):
        if key + "Cells" in cert:
            v = cert[key + "Cells"][i][j][k]
        else:
            v = cert.get(key, one)
        return v["num"] / v["den"]
    tot = 0.0
    for i in range(N):
        for j in range(M):
            for k in range(K):
                if inside is not None and not inside[i][j][k]:
                    continue
                p = _from_json(cert["uh"][i][j][k])
                grad = [_diff(p, ax) for ax in range(3)]
                a, c = num("a", {"num": 1, "den": 1}, i, j, k), num("c", {"num": 0, "den": 1},
                                                                    i, j, k)
                box = ((grid[0][i], grid[0][i + 1]), (grid[1][j], grid[1][j + 1]),
                       (grid[2][k], grid[2][k + 1]))
                for px, py, pz, w in _points(box):
                    pt = (px, py, pz)
                    tot += w * (a * sum(_evalf(q, pt) ** 2 for q in grad) +
                                c * _evalf(p, pt) ** 2)
    return tot
