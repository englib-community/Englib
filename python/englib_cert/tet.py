"""Finite elements on a mesh of tetrahedra, and the ``tet-error`` certificate.

The model: ``-div (a grad u) + c u = f`` in a solid made of tetrahedra, for example steady heat in a
part. Each face on the surface has a fixed value, a given inflow, exchanges heat with the air, or is
insulated. ``tet_fem``
solves it with linear elements (floats, not trusted). ``tet_error_certificate`` turns its answer, or
the node values of any other solver with linear elements, into a certificate. The Lean checker then
proves a bound on the energy of the error (``Englib.Core.FiniteElement.Tet``); ``tet_goal`` adds a
proved range for a quantity of interest, such as an average temperature.

A mesh is a list of ``nodes`` ``(x, y, z)`` and a list of ``tetrahedra``: four node indices, in an
order with a signed volume above 0 (``tet_orient`` puts them so). Face ``i`` of a tetrahedron is the
one opposite its corner ``i``; a face is named ``(tetrahedron, i)``.

What the surface does is given in three arguments:

* ``fixed``: a list of ``{"faces": [...], "value": v}``, with an optional ``"slope": [sx, sy, sz]``
  for a value that changes linearly: ``v + sx x + sy y + sz z``;
* ``inflow``: a dict ``{face: amount}``, the amount that enters through that face (for heat, a
  power). ``tet_spread`` shares a total out over several faces;
* ``exchange``: a dict ``{face: (h, outside)}``: what enters is ``h (outside - u)``, for heat lost
  to the air at the temperature ``outside``. ``h`` is for the whole face: the film coefficient times
  the area. ``tet_film`` gives it for several faces.

Every other face on the surface is insulated.
"""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _GAUSS4, _grid, _rat, read_fraction
from .tri import _one_thread, _solve_rows

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "tet_boundary",
    "tet_error_certificate",
    "tet_fem",
    "tet_film",
    "tet_goal",
    "tet_grid",
    "tet_orient",
    "tet_spread",
]

#: The corners of face ``i``, in the order whose vector product points out (as in the checker).
_FACE = ((1, 2, 3), (0, 3, 2), (0, 1, 3), (0, 2, 1))

#: The six ways from one corner of a box to the opposite one along its edges: one tetrahedron each.
_PATHS = ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))

#: How far the bound computed in floats is raised, so that the checker's exact one stays below it.
_TOL_MARGIN = 1e-6

#: The smallest bound written: floats cannot tell smaller ones from 0.
_TOL_LEAST = 1e-9


# ---------------------------------------------------------------------------------------------
# Vectors and meshes
# ---------------------------------------------------------------------------------------------


def _minus(p, q):
    return (p[0] - q[0], p[1] - q[1], p[2] - q[2])


def _dot(p, q):
    return p[0] * q[0] + p[1] * q[1] + p[2] * q[2]


def _cross(p, q):
    return (p[1] * q[2] - p[2] * q[1], p[2] * q[0] - p[0] * q[2], p[0] * q[1] - p[1] * q[0])


def _normals(Q):
    """The vector ``(Q - P) x (R - P)`` of each face: outward, twice as long as the area."""
    return [_cross(_minus(Q[b], Q[a]), _minus(Q[c], Q[a])) for a, b, c in _FACE]


def _six_volumes(Q):
    return _dot(_minus(Q[1], Q[0]), _cross(_minus(Q[2], Q[0]), _minus(Q[3], Q[0])))


def tet_orient(nodes, tetrahedra):
    """The tetrahedra with two corners exchanged where the signed volume is below 0. Do this before
    naming faces: it changes their numbers."""
    out = []
    for t in tetrahedra:
        a, b, c, d = t
        flip = _six_volumes([nodes[v] for v in t]) < 0
        out.append([a, b, d, c] if flip else [a, b, c, d])
    return out


def tet_grid(xs, ys, zs, inside=None):
    """A mesh of the boxes of a grid, each cut into six tetrahedra.

    ``xs``, ``ys`` and ``zs`` are the grid planes; ``inside(i, j, k)`` says whether the box between
    planes ``i`` and ``i + 1``, ``j`` and ``j + 1``, ``k`` and ``k + 1`` is part of the solid (all
    if ``None``). Returns ``(nodes, tetrahedra, boundary)``, with ``boundary`` the list of faces
    ``(tetrahedron, face)`` on the surface."""
    nodes, index, tetrahedra = [], {}, []

    def node(at):
        if at not in index:
            index[at] = len(nodes)
            nodes.append((xs[at[0]], ys[at[1]], zs[at[2]]))
        return index[at]
    for i in range(len(xs) - 1):
        for j in range(len(ys) - 1):
            for k in range(len(zs) - 1):
                if inside is not None and not inside(i, j, k):
                    continue
                for path in _PATHS:
                    at = [i, j, k]
                    corners = [node(tuple(at))]
                    for axis in path:
                        at[axis] += 1
                        corners.append(node(tuple(at)))
                    tetrahedra.append(corners)
    tetrahedra = tet_orient(nodes, tetrahedra)
    return nodes, tetrahedra, tet_boundary(tetrahedra)


def _faces_by_nodes(tetrahedra):
    """For each set of three nodes, the faces ``(tetrahedron, face)`` with these corners."""
    out = {}
    for k, t in enumerate(tetrahedra):
        for i in range(4):
            out.setdefault(tuple(sorted(t[j] for j in _FACE[i])), []).append((k, i))
    return out


def tet_boundary(tetrahedra):
    """The faces ``(tetrahedron, face)`` that no other tetrahedron shares."""
    return sorted(f[0] for f in _faces_by_nodes(tetrahedra).values() if len(f) == 1)


def tet_film(nodes, tetrahedra, faces, film, outside, digits=9):
    """A dict for ``exchange``: the ``faces`` lose heat to surroundings at ``outside``, with the
    coefficient ``film`` per unit of area. The coefficient of each face, ``film`` times its area, is
    rounded to ``digits`` digits."""
    out = {}
    for k, i in faces:
        a, b, c = (tuple(float(v) for v in nodes[tetrahedra[k][j]]) for j in _FACE[i])
        n = _cross(_minus(b, a), _minus(c, a))
        h = float(film) * math.sqrt(_dot(n, n)) / 2
        if h <= 0:
            raise ValueError("film: must be above 0")
        out[(k, i)] = (Fraction(f"{h:.{digits - 1}e}"), read_fraction(outside))
    return out


def tet_spread(nodes, tetrahedra, faces, total, digits=9):
    """The inflow ``total`` shared out over ``faces`` in proportion to their areas: a dict for
    ``inflow``. The shares are rounded, and add up to ``total`` exactly."""
    faces = [tuple(f) for f in faces]
    area = []
    for k, i in faces:
        a, b, c = (tuple(float(v) for v in nodes[tetrahedra[k][j]]) for j in _FACE[i])
        n = _cross(_minus(b, a), _minus(c, a))
        area.append(math.sqrt(_dot(n, n)))
    total = read_fraction(total)
    whole = sum(area)
    out = {f: _grid(float(total) * s / whole, 10 ** digits) for f, s in zip(faces, area)}
    out[faces[-1]] += total - sum(out.values())
    return out


# ---------------------------------------------------------------------------------------------
# Finite elements (floats; not trusted)
# ---------------------------------------------------------------------------------------------


def _cells(value, table, n):
    if table is not None:
        if len(table) != n:
            raise ValueError(f"need one value per tetrahedron ({n}), got {len(table)}")
        return list(table)
    return [value] * n


def _fixed_values(nodes, tetrahedra, fixed):
    """The value at each node of a fixed face."""
    held = {}
    for g in fixed:
        v, s = read_fraction(g["value"]), [read_fraction(x) for x in g.get("slope", (0, 0, 0))]
        for k, i in g["faces"]:
            for j in _FACE[i]:
                nd = tetrahedra[k][j]
                val = v + _dot(s, nodes[nd])
                if held.setdefault(nd, val) != val:
                    raise ValueError(f"node {nd} has two different fixed values: {held[nd]} and "
                                     f"{val}; a solution that is continuous there cannot have both")
    return held


def _fem(P, tetrahedra, A, C, F, held, inflow, L=None, exchange=None):
    """Node values of the linear finite element solution (floats)."""
    held = {nd: float(v) for nd, v in held.items()}
    free = [nd for nd in range(len(P)) if nd not in held]
    col = {nd: r for r, nd in enumerate(free)}
    K = [{} for _ in free]
    rhs = [0.0] * len(free)
    Pf = [tuple(float(v) for v in p) for p in P]
    for k, t in enumerate(tetrahedra):
        Q = [Pf[nd] for nd in t]
        J = _six_volumes(Q)
        vol, a, c = J / 6, float(A[k]), float(C[k])
        grads = [tuple(-v / J for v in n) for n in _normals(Q)]
        for r in range(4):
            row = col.get(t[r])
            if row is None:
                continue
            rhs[row] += float(F[k]) * vol / 4
            if L is not None:
                rhs[row] += vol * _dot([float(v) for v in L[k]], grads[r])
            for s in range(4):
                kv = a * vol * _dot(grads[r], grads[s]) + c * vol / 20 * (2 if r == s else 1)
                if t[s] in col:
                    K[row][col[t[s]]] = K[row].get(col[t[s]], 0.0) + kv
                else:
                    rhs[row] -= kv * held[t[s]]
    for (k, i), q in inflow.items():
        for j in _FACE[i]:
            row = col.get(tetrahedra[k][j])
            if row is not None:
                rhs[row] += float(q) / 3
    for (k, i), h in (exchange or {}).items():
        on = [tetrahedra[k][j] for j in _FACE[i]]
        for p in on:
            row = col.get(p)
            if row is None:
                continue
            for q in on:
                v = float(h) / 12 * (2 if p == q else 1)
                if q in col:
                    K[row][col[q]] = K[row].get(col[q], 0.0) + v
                else:
                    rhs[row] -= v * held[q]
    used = {nd for t in tetrahedra for nd in t}
    for nd in free:
        if nd not in used:
            K[col[nd]] = {col[nd]: 1.0}
    sol = _solve_rows(K, rhs) if free else []
    return [held[nd] if nd in held else sol[col[nd]] for nd in range(len(P))]


def tet_fem(*, nodes, tetrahedra, a, f, fixed, inflow=None, c=0, a_cells=None, c_cells=None,
            f_cells=None, exchange=None):
    """Linear finite elements for ``-div (a grad u) + c u = f``. ``fixed``, ``inflow`` and
    ``exchange`` say what the surface does (see the module's docstring). Returns the value at each
    node (floats)."""
    n = len(tetrahedra)
    P = [tuple(Fraction(v) for v in p) for p in nodes]
    held = _fixed_values(P, tetrahedra, fixed)
    return _fem(P, tetrahedra, _cells(a, a_cells, n), _cells(c, c_cells, n),
                _cells(f, f_cells, n), held, *_entering(inflow, exchange))


def _entering(inflow, exchange):
    """``(amounts, None, coefficients)`` for ``_fem``: what enters each face if ``u`` is 0 there,
    and the exchange coefficients."""
    amount = dict(inflow or {})
    coef = {x: read_fraction(h) for x, (h, _) in (exchange or {}).items()}
    amount.update({x: coef[x] * read_fraction(v) for x, (_, v) in (exchange or {}).items()})
    return amount, None, coef


# ---------------------------------------------------------------------------------------------
# The balanced flux
# ---------------------------------------------------------------------------------------------


class _Mesh:
    """The mesh and the model of a certificate, as fractions, with what the two problems (the
    solution and its dual) share."""

    def __init__(self, P, tetrahedra, A, C, fixed, given, exchange=None):
        self.P, self.T, self.A, self.C = P, tetrahedra, A, C
        self.fixed, self.given = fixed, given        # sets of faces
        self.exchange = exchange or {}               # {face: coefficient}
        self.n = len(tetrahedra)
        self.factors = None                          # of the matrix of `_closest`, once known
        self.corner = [[P[nd] for nd in t] for t in tetrahedra]
        self.J = [_six_volumes(Q) for Q in self.corner]
        for k, J in enumerate(self.J):
            if J <= 0:
                raise ValueError(f"tetrahedron {k}: signed volume not above 0 (use tet_orient)")
        self.floats = [[tuple(float(v) for v in p) for p in Q] for Q in self.corner]
        # Unknown flows: one per face that is not a given one; +1 out of the first tetrahedron.
        self.face_id, self.faces, self.other = {}, [], {}
        for key, at in _faces_by_nodes(tetrahedra).items():
            if len(at) > 2:
                raise ValueError(f"nodes {key}: {len(at)} tetrahedra share this face")
            if len(at) == 1 and at[0] in given:
                continue
            for sg, x in zip((1, -1), at):
                self.face_id[x] = (len(self.faces), sg)
            if len(at) == 2:
                self.other[at[0]], self.other[at[1]] = at[1], at[0]
            self.faces.append(at)
        # A tree of tetrahedra grown from the faces where any flow may leave (those that are fixed
        # or exchange), to make the balance exact.
        self.parent, self.order = {}, []
        for k, i in sorted(set(fixed) | set(self.exchange)):
            if k not in self.parent:
                self.parent[k] = (self.face_id[(k, i)], None)
                self.order.append(k)
        for k in self.order:                         # breadth first; it grows as we go
            for i in range(4):
                o = self.other.get((k, i))
                if o is not None and o[0] not in self.parent:
                    self.parent[o[0]] = (self.face_id[o], k)
                    self.order.append(o[0])
        if len(self.order) < self.n:
            k = next(k for k in range(self.n) if k not in self.parent)
            raise ValueError(f"tetrahedron {k}: this part of the solid has no face that is "
                             "fixed or exchanges")

    def flows(self, U, load, inflow, L, digits):
        """The flows of a balanced field close to ``a grad u_h - L``: exactly ``load[k]`` out of
        each tetrahedron, exactly the given inflows, the same on both sides of a shared face.
        For a face that exchanges, ``inflow`` holds what would enter if ``u`` were 0."""
        n, faces = self.n, self.faces
        out = [[Fraction(0)] * 4 for _ in range(n)]
        for (k, i), q in inflow.items():
            if (k, i) not in self.exchange:
                out[k][i] = q                        # what `a grad u` sends out is what enters
        # The simplest field with flows x (Raviart–Thomas) has, per tetrahedron, the energy
        # x . M x; the flows sought minimise the energy of the mismatch, under the balance.
        local, target = [], []
        self.wanted = {}
        for k in range(n):
            Q, J = self.floats[k], float(self.J[k])
            m = [sum(p[j] for p in Q) / 4 for j in range(3)]
            spread = sum(_dot(_minus(p, m), _minus(p, m)) for p in Q) / 20
            w = (2 / J) ** 2 * J / 6 / float(self.A[k])
            M = [[w * (spread + _dot(_minus(m, Q[r]), _minus(m, Q[s]))) for s in range(4)]
                 for r in range(4)]
            u = [float(U[nd]) for nd in self.T[k]]
            N = _normals(Q)
            grad = [-sum(u[i] * N[i][j] for i in range(4)) / J for j in range(3)]
            fld = [float(self.A[k]) * grad[j] - float(L[k][j]) for j in range(3)]
            # The integral of the target field against each basis field, over a.
            b = [2 / J * J / 6 / float(self.A[k]) * _dot(fld, _minus(m, Q[r])) for r in range(4)]
            for i in range(4):                       # the mismatch with the exchange, over h
                if (k, i) in self.exchange:
                    M[i][i] += 1 / float(self.exchange[(k, i)])
                    want = self.entering(U, inflow, (k, i))
                    self.wanted[(k, i)] = sum(want) / 3
                    b[i] += sum(want) / 3 / float(self.exchange[(k, i)])
            local.append(M)
            target.append((b, [_dot(fld, v) / 2 for v in N]))
        x = self._closest(local, target, load, out)
        flow = [_grid(v, 10 ** digits) for v in x]
        left = []
        for k in range(n):
            s = sum(out[k])
            for i in range(4):
                if (k, i) in self.face_id:
                    r, sg = self.face_id[(k, i)]
                    s += sg * flow[r]
            left.append(load[k] - s)
        for k in reversed(self.order):
            (r, sg), p = self.parent[k]
            flow[r] += sg * left[k]                  # k now sends out exactly its load
            if p is not None:
                left[p] += left[k]
        for x, (r, sg) in self.face_id.items():
            out[x[0]][x[1]] = sg * flow[r]
        return out

    def _closest(self, local, target, load, out):
        """The flows (floats) with the least energy of the mismatch, under the balance of every
        tetrahedron: exactly with scipy; without it, with the energy's cross terms left out."""
        n, m = self.n, len(self.faces)
        res = [float(load[k]) - float(sum(out[k])) for k in range(n)]
        b = [0.0] * m
        for r, at in enumerate(self.faces):
            for sg, (k, i) in zip((1, -1), at):
                b[r] += sg * (target[k][0][i]
                              - sum(local[k][i][j] * float(out[k][j]) for j in range(4)))
        try:
            import numpy as np
            from scipy.sparse import csc_matrix
            from scipy.sparse.linalg import splu
        except ImportError:
            pass
        else:
            if self.factors is not None:             # the same matrix as last time
                lu, size = self.factors
                return [float(v) for v in lu.solve(np.array(b + [v * size for v in res]))[:m]]
            at = {}
            for k in range(n):
                ids = [self.face_id.get((k, i)) for i in range(4)]
                for i, x in enumerate(ids):
                    if x is None:
                        continue
                    at[(x[0], m + k)] = at[(m + k, x[0])] = float(x[1])
                    for j, y in enumerate(ids):
                        if y is not None:
                            e = (x[0], y[0])
                            at[e] = at.get(e, 0.0) + x[1] * y[1] * local[k][i][j]
            # The two blocks have different units: scale the balance to the size of the energy.
            size = sum(at[(r, r)] for r in range(m)) / m
            rows, cols = zip(*at)
            vals = [v if max(e) < m else v * size for e, v in at.items()]
            A = csc_matrix((vals, (rows, cols)), (m + n, m + n))
            with _one_thread():
                lu = splu(A)
                sol = lu.solve(np.array(b + [v * size for v in res]))
            self.factors = lu, size
            return [float(v) for v in sol[:m]]
        guess, weight = [], []
        for at in self.faces:
            est = [sg * target[k][1][i] for sg, (k, i) in zip((1, -1), at)]
            w = [local[k][i][i] for k, i in at]
            if at[0] in self.exchange:               # two targets: the slope, and the exchange
                w1 = 1 / float(self.exchange[at[0]])
                est, w = [est[0], self.wanted[at[0]]], [w[0] - w1, w1]
            guess.append(sum(e * v for e, v in zip(est, w)) / sum(w))
            weight.append(1 / sum(w))
        Lap = [{} for _ in range(n)]
        for r, at in enumerate(self.faces):
            ent = [(k, sg) for sg, (k, _) in zip((1.0, -1.0), at)]
            for k, sg in ent:
                res[k] -= sg * guess[r]
                for k2, s2 in ent:
                    Lap[k][k2] = Lap[k].get(k2, 0.0) + sg * s2 * weight[r]
        lam = _solve_rows(Lap, res)
        return [guess[r] + weight[r] * sum(sg * lam[k] for sg, (k, _) in zip((1, -1), at))
                for r, at in enumerate(self.faces)]

    def entering(self, U, inflow, x):
        """What enters a face that exchanges, from the values of ``u_h`` at its three corners
        (floats, for the whole face)."""
        q, h = float(inflow.get(x, 0)), float(self.exchange[x])
        return [q - h * float(U[self.T[x[0]][j]]) for j in _FACE[x[1]]]

    def load(self, U, F):
        """The integral of ``c u_h - f`` over each tetrahedron: what must flow out."""
        return [self.J[k] / 6 * ((self.C[k] * sum(U[nd] for nd in self.T[k]) / 4
                                  if self.C[k] else 0) - F[k]) for k in range(self.n)]

    def eta2(self, U, out, L, inflow, at_corners=False, faces=1):
        """The bound ``Σ ∫ |σ - a grad u_h + L|² / a``, plus the mismatch on the faces that exchange
        (floats, counted ``faces`` times). ``L`` is a vector per tetrahedron, or one at each of its
        corners."""
        total = 0.0
        for x, h in self.exchange.items():
            miss = [float(out[x[0]][x[1]]) - v for v in self.entering(U, inflow, x)]
            total += faces * (sum(v * v for v in miss) + sum(miss) ** 2) / 12 / float(h)
        for k in range(self.n):
            Q, J, a = self.floats[k], float(self.J[k]), float(self.A[k])
            u, w = [float(U[nd]) for nd in self.T[k]], [float(v) for v in out[k]]
            N = _normals(Q)
            sg = [a * sum(u[i] * N[i][j] for i in range(4)) / J for j in range(3)]
            load = L[k] if at_corners else [L[k]] * 4
            at = [[sg[j] + float(load[r][j]) +
                   2 / J * sum(w[i] * (Q[r][j] - Q[i][j]) for i in range(4)) for j in range(3)]
                  for r in range(4)]
            if not self.C[k]:                        # linear: exact from the corners
                s = [sum(v[j] for v in at) for j in range(3)]
                total += J / 120 * (sum(_dot(v, v) for v in at) + _dot(s, s)) / a
                continue
            v = [float(self.C[k]) * x for x in u]
            for lam, wt in _points():
                t = [sum(lm * q[j] for lm, q in zip(lam, at)) for j in range(3)]
                for r in range(4):
                    for s_ in range(r + 1, 4):
                        cf = (v[r] - v[s_]) / 4 * lam[r] * lam[s_]
                        t = [t[j] + cf * (Q[s_][j] - Q[r][j]) for j in range(3)]
                total += J * wt * _dot(t, t) / a
        return total


def _points():
    """Points (barycentric coordinates) and weights on the reference tetrahedron, exact for
    polynomials of degree 5: Gauss points on the cube, folded onto it."""
    out = []
    for x, wx in _GAUSS4:
        r = (1 + x) / 2
        for y, wy in _GAUSS4:
            s = (1 - r) * (1 + y) / 2
            for z, wz in _GAUSS4:
                t = (1 - r - s) * (1 + z) / 2
                out.append(((1 - r - s - t, r, s, t),
                            wx * wy * wz / 8 * (1 - r) * (1 - r - s)))
    return out


# ---------------------------------------------------------------------------------------------
# The certificate
# ---------------------------------------------------------------------------------------------


def _bound(eta2):
    """A short fraction a little above the square root of ``eta2``, and above 0 also when a problem
    is solved exactly."""
    v = max(math.sqrt(eta2) * (1 + _TOL_MARGIN), _TOL_LEAST)
    unit = 10 ** (6 - math.floor(math.log10(v)))
    return Fraction(math.ceil(v * unit), unit)


class _Data:
    """What a certificate says about the model and its solution, read, rounded to ``digits``
    decimals, and checked."""

    def __init__(self, nodes, tetrahedra, A, f, U, fixed, inflow, c, c_cells, f_cells, exchange,
                 digits):
        def fr(v):
            return _grid(v, 10 ** digits)
        n = len(tetrahedra)
        self.T = [list(t) for t in tetrahedra]
        self.P = [tuple(fr(v) for v in p) for p in nodes]
        self.A = [fr(v) for v in A]
        self.C = [fr(v) for v in _cells(c, c_cells, n)]
        self.F = [fr(v) for v in _cells(f, f_cells, n)]
        self.fixed = [{"faces": sorted(tuple(x) for x in g["faces"]), "value": fr(g["value"]),
                       "slope": [fr(v) for v in g.get("slope", (0, 0, 0))]} for g in fixed]
        self.inflow = {tuple(x): fr(q) for x, q in (inflow or {}).items()}
        self.exchange = {tuple(x): (read_fraction(h), read_fraction(v))
                         for x, (h, v) in (exchange or {}).items()}
        self.held_faces = {x for g in self.fixed for x in g["faces"]}
        bnd = set(tet_boundary(self.T))
        if not self.held_faces and not self.exchange:
            raise ValueError("at least one face must be fixed or exchange")
        given = [self.held_faces, set(self.inflow), set(self.exchange)]
        twice = {x for r in range(3) for s in range(r) for x in given[r] & given[s]}
        if twice:
            raise ValueError(f"faces in two of fixed, inflow and exchange: {sorted(twice)}")
        if set().union(*given) - bnd:
            raise ValueError(f"not on the surface: {sorted(set().union(*given) - bnd)}")
        if any(h <= 0 for h, _ in self.exchange.values()):
            raise ValueError("exchange: the coefficients must be above 0")
        self.insulated = bnd - set().union(*given)
        held = _fixed_values(self.P, self.T, self.fixed)
        if len(U) != len(self.P):
            raise ValueError(f"need one value per node ({len(self.P)}), got {len(U)}")
        self.U = [held.get(nd, fr(v)) for nd, v in enumerate(U)]
        self.enter, _, self.coef = _entering(self.inflow, self.exchange)

    def mesh(self, A):
        """The mesh with the coefficient ``A`` per tetrahedron."""
        return _Mesh(self.P, self.T, A, self.C, self.held_faces,
                     self.insulated | set(self.inflow), self.coef)

    def written(self) -> dict:
        """The fields of a certificate that say all this."""
        cert = {"nodes": [[_rat(v) for v in p] for p in self.P],
                "tetrahedra": self.T,
                "f": _rat(self.F[0]),
                "u": [_rat(v) for v in self.U],
                "fixed": [dict(faces=[list(x) for x in g["faces"]], value=_rat(g["value"]),
                               **({"slope": [_rat(v) for v in g["slope"]]} if any(g["slope"])
                                  else {})) for g in self.fixed]}
        if self.inflow:
            cert["inflow"] = [{"face": list(x), "value": _rat(q)}
                              for x, q in sorted(self.inflow.items())]
        if self.exchange:
            cert["exchange"] = [{"face": list(x), "value": _rat(h), "outside": _rat(v)}
                                for x, (h, v) in sorted(self.exchange.items())]
        if self.insulated:
            cert["insulated"] = [list(x) for x in sorted(self.insulated)]
        if any(v != self.F[0] for v in self.F):
            cert["fCells"] = [_rat(v) for v in self.F]
        if any(self.C):
            if all(v == self.C[0] for v in self.C):
                cert["c"] = _rat(self.C[0])
            else:
                cert["cCells"] = [_rat(v) for v in self.C]
        return cert


def tet_error_certificate(*, nodes, tetrahedra, a, f, U, fixed, inflow=None, c=0, a_cells=None,
                          c_cells=None, f_cells=None, exchange=None, tol=None, digits=9) -> dict:
    """A ``tet-error`` certificate for ``-div (a grad u) + c u = f``, from the values ``U`` of a
    linear finite element solution at the nodes (``tet_fem`` gives them, or any other solver).
    ``fixed``, ``inflow`` and ``exchange`` say what the surface does (see the module's docstring);
    every other face on the surface is written as insulated. ``f`` is constant, everywhere or on
    each tetrahedron (``f_cells``).

    The certificate holds, besides the node values, how much of a *balanced* flux goes through each
    face: the field of the simplest kind (Raviart–Thomas) closest to ``a grad u_h`` that carries the
    load exactly. With scipy it is the closest one; without it, one nearly as close.

    Numbers are rounded to ``digits`` decimals; in units where the values are very small, use more.
    ``tol`` defaults to the bound found, rounded up."""
    d = _Data(nodes, tetrahedra, _cells(a, a_cells, len(tetrahedra)), f, U, fixed, inflow, c,
              c_cells, f_cells, exchange, digits)
    M = d.mesh(d.A)
    zero = [(0, 0, 0)] * M.n
    out = M.flows(d.U, M.load(d.U, d.F), d.enter, zero, digits)
    if tol is None:
        tol = _bound(M.eta2(d.U, out, zero, d.enter))
    cert = {"kind": "tet-error", "a": _rat(d.A[0]),
            "flow": [[_rat(v) for v in w] for w in out], "tol": _rat(read_fraction(tol)),
            **d.written()}
    if any(v != d.A[0] for v in d.A):
        cert["aCells"] = [_rat(v) for v in d.A]
    return cert


def tet_goal(cert, *, weight=None, weight_slope=None, face_weight=None, digits=9) -> dict:
    """The certificate ``cert`` with a quantity of interest and its proved range:

    ``Q(u) = Σ ∫ (weight · u + weight_slope · grad u)`` over the tetrahedra, plus each number of
    ``face_weight`` times the average of ``u`` on its face.

    ``weight`` is a list with one number per tetrahedron, ``weight_slope`` a list of three numbers
    per tetrahedron, ``face_weight`` a dict ``{face: number}`` for faces that are not fixed. For the
    average over some tetrahedra, use ``1 / volume`` on them and 0 elsewhere; for the average over
    a surface, ``tet_spread(nodes, tetrahedra, faces, 1)``.

    It solves the dual problem (the load is the quantity of interest), builds its balanced flux
    and computes the range: the estimate plus or minus the product of the two bounds."""
    def fr(v):
        return _grid(v, 10 ** digits)
    T, n = cert["tetrahedra"], len(cert["tetrahedra"])
    P = [tuple(read_fraction(v) for v in p) for p in cert["nodes"]]

    def cells(key, one):
        return ([read_fraction(v) for v in cert[key]] if key in cert
                else [read_fraction(cert.get(one, 0))] * n)
    A, C, F = cells("aCells", "a"), cells("cCells", "c"), cells("fCells", "f")
    held = {tuple(x) for g in cert["fixed"] for x in g["faces"]}
    given = {tuple(e["face"]): read_fraction(e["value"]) for e in cert.get("inflow", [])}
    given.update({tuple(x): Fraction(0) for x in cert.get("insulated", [])})
    coef = {tuple(e["face"]): read_fraction(e["value"]) for e in cert.get("exchange", [])}
    enter = dict(given)
    enter.update({tuple(e["face"]): coef[tuple(e["face"])] * read_fraction(e["outside"])
                  for e in cert.get("exchange", [])})
    W = [fr(v) for v in weight] if weight is not None else [Fraction(0)] * n
    WL = ([tuple(fr(v) for v in w) for w in weight_slope] if weight_slope is not None
          else [(Fraction(0),) * 3] * n)
    WF = {tuple(x): fr(v) for x, v in (face_weight or {}).items()}
    if len(W) != n or len(WL) != n:
        raise ValueError(f"need one weight per tetrahedron ({n})")
    if set(WF) - set(enter):
        raise ValueError(f"face_weight: fixed faces, or not on the surface: "
                         f"{sorted(set(WF) - set(enter))}")
    M = _Mesh(P, T, A, C, held, set(given), coef)
    nodes_held = {T[k][j]: 0 for k, i in held for j in _FACE[i]}
    Z = [fr(v) if nd not in nodes_held else Fraction(0)
         for nd, v in enumerate(_fem(P, T, A, C, W, nodes_held, WF, WL, coef))]
    out = M.flows(Z, M.load(Z, W), WF, WL, digits)
    tol_dual = _bound(M.eta2(Z, out, WL, WF))
    U = [read_fraction(v) for v in cert["u"]]
    est = _estimate(M, U, Z, F, W, WL, enter, WF)
    half = read_fraction(cert["tol"]) * tol_dual
    room = max(abs(est), half) * Fraction(1, 10 ** 12)     # the checker rounds each share
    lo = Fraction(math.floor((est - half - room) * 10 ** digits), 10 ** digits)
    hi = Fraction(math.ceil((est + half + room) * 10 ** digits), 10 ** digits)
    goal = {"z": [_rat(v) for v in Z], "flow": [[_rat(v) for v in w] for w in out],
            "tol": _rat(tol_dual), "lo": _rat(lo), "hi": _rat(hi)}
    if any(W):
        goal["weight"] = [_rat(v) for v in W]
    if any(any(w) for w in WL):
        goal["weightSlope"] = [[_rat(v) for v in w] for w in WL]
    if WF:
        goal["faceWeight"] = [{"face": list(x), "value": _rat(v)} for x, v in sorted(WF.items())]
    return dict(cert, goal=goal)


def _estimate(M, U, Z, F, W, WL, inflow, WF):
    """The quantity of interest of ``u_h`` plus the correction from ``z_h``, exactly."""
    total = Fraction(0)
    for k, t in enumerate(M.T):
        J, vol = M.J[k], M.J[k] / 6
        N = _normals(M.corner[k])
        u, z = [U[nd] for nd in t], [Z[nd] for nd in t]
        gu = [-sum(u[i] * N[i][j] for i in range(4)) / J for j in range(3)]
        gz = [-sum(z[i] * N[i][j] for i in range(4)) / J for j in range(3)]
        su, sz = sum(u), sum(z)
        total += vol * (W[k] * su / 4 + _dot(WL[k], gu) + F[k] * sz / 4 - M.A[k] * _dot(gu, gz))
        if M.C[k]:
            total -= M.C[k] * vol / 20 * (sum(p * q for p, q in zip(u, z)) + su * sz)
    for (k, i), h in M.exchange.items():
        u, z = ([v[M.T[k][j]] for j in _FACE[i]] for v in (U, Z))
        total -= h * (sum(p * q for p, q in zip(u, z)) + sum(u) * sum(z)) / 12
    for loads, v in ((inflow, Z), (WF, U)):
        for (k, i), q in loads.items():
            if q:
                total += q * sum(v[M.T[k][j]] for j in _FACE[i]) / 3
    return total
