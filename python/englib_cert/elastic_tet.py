"""3D linear elasticity on a mesh of tetrahedra, and the ``elastic-tet-error`` certificate.

The model: a solid made of tetrahedra, small displacements, a linear material ``σ = C ε − l`` in
Voigt's notation (strain ``(ε_xx, ε_yy, ε_zz, γ_yz, γ_xz, γ_xy)``, stress ``(σ_xx, σ_yy, σ_zz,
σ_yz, σ_xz, σ_xy)``). ``elastic_tet_fem`` solves it with linear elements (floats, not trusted).
``elastic_tet_error_certificate`` turns its answer, or the node displacements of any other solver
with linear elements, into a certificate. The Lean checker then proves a bound on the energy of the
error (``Englib.Core.FiniteElement.ElasTet``); ``elastic_tet_goal`` adds a proved range for a
quantity of interest: the average displacement of a face, or an average stress in a small volume.

Meshes and faces are as in ``tet``: face ``i`` of a tetrahedron is opposite its corner ``i``, and
is named ``(tetrahedron, i)``. What the surface does is given in two arguments:

* ``fixed``: a list of ``{"faces": [...], "parts": "xyz"}``: the named parts of the displacement
  are fixed there, to 0 or to an optional ``"value": [gx, gy, gz]``, plus an optional ``"slope"``:
  three rows of three, how each part changes along ``x``, ``y`` and ``z``;
* ``forces``: a dict ``{face: (fx, fy, fz)}``, the whole force on that face, spread evenly over it.
  ``elastic_tet_spread`` shares a total force out over several faces.

Every other face on the surface is free.

**The balanced stress.** Each tetrahedron is cut into four at its centre, and the stress is linear
on each piece (the element of Johnson and Mercier, in three dimensions). In a tetrahedron with a
constant load, such a stress is fixed by its tractions: linear on each face, nine numbers a face,
in balance of force and of moment. The tractions sought minimise the energy of the mismatch with
the finite element stress under this balance (scipy); then they are rounded, and made exact by
passing what is left of the balance from one tetrahedron to the next, down to a fixed face. The
certificate holds the finer mesh, where the displacement is the same function.
"""

from __future__ import annotations

import math
from fractions import Fraction
from functools import lru_cache

from ._common import _grid, _rat, read_fraction
from .tet import (_FACE, _TOL_LEAST, _TOL_MARGIN, _cross, _dot, _faces_by_nodes, _minus, _normals,
                  _six_volumes, tet_boundary, tet_spread)
from .tri import _one_thread, _solve_rows

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "elastic_tet_error_certificate",
    "elastic_tet_fem",
    "elastic_tet_goal",
    "elastic_tet_spread",
]

#: Voigt's order: the index of each entry ``(r, c)`` of a symmetric matrix, and the entry of each.
_V = ((0, 5, 4), (5, 1, 3), (4, 3, 2))
_PAIR = ((0, 0), (1, 1), (2, 2), (1, 2), (0, 2), (0, 1))

#: The reference tetrahedron.
_REF = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))

#: Digits kept of the largest displacement and of the largest traction, if ``digits`` is not given.
_KEEP = 9


# ---------------------------------------------------------------------------------------------
# The element
# ---------------------------------------------------------------------------------------------


def _pieces(Q):
    """The four pieces of a tetrahedron: piece ``i`` has the centre in the place of corner ``i``,
    so its face ``i`` is face ``i`` of the whole."""
    m = tuple(sum(p[j] for p in Q) / 4 for j in range(3))
    return [[m if c == i else Q[c] for c in range(4)] for i in range(4)]


@lru_cache(maxsize=1)
def _reference():
    """The stress of the element on the reference tetrahedron, from its tractions: a list of rows,
    one per number of the stress (piece, corner, part), each a dict ``{column: fraction}``. Column
    ``9 i + 3 c + a`` is part ``a`` of ``σ N`` at corner ``c`` of face ``i`` (``N`` the normal,
    twice as long as the area), column ``36 + a`` part ``a`` of the divergence. The rows hold for
    tractions that balance the divergence."""
    Q = [tuple(Fraction(v) for v in p) for p in _REF]
    pieces = _pieces(Q)
    # Unknown 24 s + 6 c + v: part v at corner c of piece s. A row: two dicts, {unknown: value} on
    # the left and {column: value} on the right.
    rows = []
    for s, P in enumerate(pieces):
        N, J = _normals(P), _six_volumes(P)
        for a in range(3):                          # the divergence, constant on each piece
            left = {}
            for c in range(4):
                for j in range(3):
                    u = 24 * s + 6 * c + _V[a][j]
                    left[u] = left.get(u, 0) - N[c][j] / J
            rows.append((left, {36 + a: Fraction(1)}))
            for c in range(3):                      # the traction on the outside face
                left = {24 * s + 6 * _FACE[s][c] + _V[a][j]: N[s][j] for j in range(3) if N[s][j]}
                rows.append((left, {9 * s + 3 * c + a: Fraction(1)}))
        for o in range(s + 1, 4):                   # the same traction on both sides inside
            # The face of piece s opposite corner o has the centre and the two other corners.
            n = N[o]
            for c in range(4):
                if c == o:
                    continue
                other = o if c == s else c          # the centre is corner o of piece o
                for a in range(3):
                    left = {}
                    for j in range(3):
                        if n[j]:
                            left[24 * s + 6 * c + _V[a][j]] = n[j]
                            left[24 * o + 6 * other + _V[a][j]] = -n[j]
                    rows.append((left, {}))
    out = [None] * 96
    done = []
    for left, right in rows:
        left, right = {u: v for u, v in left.items() if v}, dict(right)
        for p, pl, pr in done:
            f = left.get(p)
            if f:
                for src, dst in ((pl, left), (pr, right)):
                    for u, v in src.items():
                        w = dst.get(u, 0) - f * v
                        if w:
                            dst[u] = w
                        else:
                            dst.pop(u, None)
        if left:
            p = min(left)
            f = left[p]
            done.append((p, {u: v / f for u, v in left.items()},
                         {u: v / f for u, v in right.items()}))
    for p, pl, pr in reversed(done):
        row = dict(pr)
        for u, v in pl.items():
            if u != p:
                for col, w in out[u].items():
                    row[col] = row.get(col, 0) - v * w
        out[p] = {col: w for col, w in row.items() if w}
    return out


@lru_cache(maxsize=1)
def _reference_ints():
    """``_reference`` over one denominator: ``(denominator, rows of (column, whole number))``."""
    rows = _reference()
    den = math.lcm(*(v.denominator for r in rows for v in r.values()))
    return den, [[(c, int(v * den)) for c, v in sorted(r.items())] for r in rows]


def _adjugate(Q):
    """The edges from corner 0 (columns of ``F``), and the matrix ``J F⁻¹`` (rows)."""
    e = [_minus(Q[i], Q[0]) for i in (1, 2, 3)]
    return e, [_cross(e[1], e[2]), _cross(e[2], e[0]), _cross(e[0], e[1])]


def _whole(vectors):
    """Vectors of fractions as whole numbers over one denominator."""
    den = math.lcm(*(v.denominator for w in vectors for v in w))
    return den, [[v.numerator * (den // v.denominator) for v in w] for w in vectors]


def _element_stress(Q, J, tractions, div):
    """The stress of the element, exactly: for each piece and corner, six numbers. ``tractions`` is
    ``σ N`` at the three corners of each face (12 vectors), ``div`` the divergence."""
    edges, adj = _adjugate(Q)
    de, E = _whole(edges)
    da, A = _whole(adj)
    dt, T = _whole(list(tractions) + [[J * v for v in div]])
    dr, rows = _reference_ints()
    hat = [_dot(A[a], w) for w in T for a in range(3)]
    # σ = F σ̂ Fᵀ / J, with σ̂ from F⁻¹ w = adj w / J, and div̂ σ̂ = J F⁻¹ div = adj (J div) / J.
    den = dr * da * dt * de * de * (J * J)
    out = []
    for s in range(4):
        for c in range(4):
            h = [sum(v * hat[col] for col, v in rows[24 * s + 6 * c + v_]) for v_ in range(6)]
            H = [[h[_V[r][q]] for q in range(3)] for r in range(3)]
            FH = [[sum(E[m][r] * H[m][q] for m in range(3)) for q in range(3)] for r in range(3)]
            out.append([Fraction(sum(FH[r][m] * E[m][q] for m in range(3))) / den
                        for r, q in _PAIR])
    return [out[4 * s:4 * s + 4] for s in range(4)]


# ---------------------------------------------------------------------------------------------
# The model, as fractions
# ---------------------------------------------------------------------------------------------


def elastic_tet_spread(nodes, tetrahedra, faces, total, digits=9):
    """The force ``total`` (three numbers) shared out over ``faces`` in proportion to their areas: a
    dict for ``forces``. The shares are rounded, and add up to ``total`` exactly."""
    parts = [tet_spread(nodes, tetrahedra, faces, v, digits) for v in total]
    return {f: tuple(p[f] for p in parts) for f in parts[0]}


def _strain(Q, J, u):
    """The strain of the linear displacement with values ``u`` at the corners."""
    N = _normals(Q)
    g = [[-sum(u[i][a] * N[i][j] for i in range(4)) / J for j in range(3)] for a in range(3)]
    return [g[0][0], g[1][1], g[2][2], g[1][2] + g[2][1], g[0][2] + g[2][0], g[0][1] + g[1][0]]


def _held(P, tetrahedra, fixed):
    """The fixed parts of the displacement: ``{(node, part): value}``."""
    held = {}
    for g in fixed:
        for k, i in g["faces"]:
            for j in _FACE[i]:
                nd = tetrahedra[k][j]
                for a in g["parts"]:
                    a = "xyz".index(a)
                    v = g["value"][a] + _dot(g["slope"][a], P[nd])
                    if held.setdefault((nd, a), v) != v:
                        raise ValueError(f"node {nd}, {'xyz'[a]}: two different fixed values, "
                                         f"{held[(nd, a)]} and {v}")
    return held


def _fr(v):
    return v if isinstance(v, Fraction) else Fraction(str(v)) if isinstance(v, float) else \
        read_fraction(v)


class _Solid:
    """The mesh, the materials and the surface, as fractions: what the problem and its dual have in
    common."""

    def __init__(self, nodes, tetrahedra, materials, material, fixed, digits=9):
        self.P = [tuple(_grid(v, 10 ** digits) for v in p) for p in nodes]
        self.T = [list(t) for t in tetrahedra]
        self.n = n = len(self.T)
        self.C = [[[_fr(v) for v in r] for r in m] for m in materials]
        self.mat = list(material) if material is not None else [0] * n
        if len(self.mat) != n:
            raise ValueError(f"need one material per tetrahedron ({n}), got {len(self.mat)}")
        zero = ((0, 0, 0),) * 3
        self.fixed = [{"faces": sorted(tuple(x) for x in g["faces"]), "parts": g["parts"],
                       "value": [_fr(v) for v in g.get("value", zero[0])],
                       "slope": [[_fr(v) for v in r] for r in g.get("slope", zero)]}
                      for g in fixed]
        self.surface = tet_boundary(self.T)
        self.parts = {}
        for g in self.fixed:
            if not g["parts"] or set(g["parts"]) - set("xyz"):
                raise ValueError(f"fixed: parts must be letters among x, y, z: {g['parts']!r}")
            for x in g["faces"]:
                if x in self.parts:
                    raise ValueError(f"face {x} is listed twice in fixed")
                self.parts[x] = {"xyz".index(a) for a in g["parts"]}
        on = set(self.surface)
        if set(self.parts) - on:
            raise ValueError(f"fixed: not on the surface: {sorted(set(self.parts) - on)}")
        self.corner = [[self.P[nd] for nd in t] for t in self.T]
        self.J = [_six_volumes(Q) for Q in self.corner]
        for k, J in enumerate(self.J):
            if J <= 0:
                raise ValueError(f"tetrahedron {k}: signed volume not above 0 (use tet_orient)")

    def check_forces(self, forces, what):
        """Forces as fractions, 0 along the fixed parts."""
        out = {tuple(x): tuple(_fr(v) for v in f) for x, f in (forces or {}).items()}
        for x, f in out.items():
            if x not in self.faces_set():
                raise ValueError(f"{what}: face {x} is not on the surface")
            if any(f[a] for a in self.parts.get(x, ())):
                raise ValueError(f"{what}: face {x}: the displacement is fixed along this force")
        return out

    def faces_set(self):
        if not hasattr(self, "_on"):
            self._on = set(self.surface)
        return self._on

    def fem(self, held, b, l, forces):  # noqa: E741
        """Node displacements of the linear finite element solution (floats)."""
        C = [[[float(v) for v in r] for r in m] for m in self.C]
        col, N = {}, len(self.P)
        for t in self.T:
            for nd in t:
                for a in range(3):
                    if (nd, a) not in held:
                        col.setdefault((nd, a), len(col))
        K, rhs = [{} for _ in col], [0.0] * len(col)
        for k, t in enumerate(self.T):
            Q = [tuple(float(v) for v in p) for p in self.corner[k]]
            J = _six_volumes(Q)
            g = [tuple(-v / J for v in w) for w in _normals(Q)]
            B, at = [], []
            for c in range(4):
                for a in range(3):
                    e = [0.0] * 6
                    for j in range(3):
                        e[_V[a][j]] = g[c][j]
                    B.append(e)
                    at.append((t[c], a))
            D = C[self.mat[k]]
            load, lk = [float(v) for v in b[k]], [float(v) for v in l[k]]
            for r, e in enumerate(B):
                row = col.get(at[r])
                if row is None:
                    continue
                s = [sum(e[i] * D[i][j] for i in range(6) if e[i]) for j in range(6)]
                rhs[row] += J / 6 * (load[at[r][1]] / 4 + sum(p * q for p, q in zip(e, lk)))
                for q, f in enumerate(B):
                    v = J / 6 * sum(x * y for x, y in zip(s, f))
                    if at[q] in col:
                        K[row][col[at[q]]] = K[row].get(col[at[q]], 0.0) + v
                    else:
                        rhs[row] -= v * float(held[at[q]])
        for (k, i), f in forces.items():
            for j in _FACE[i]:
                for a in range(3):
                    row = col.get((self.T[k][j], a))
                    if row is not None:
                        rhs[row] += float(f[a]) / 3
        sol = _solve_rows(K, rhs) if col else []
        return [[float(held[(nd, a)]) if (nd, a) in held else
                 sol[col[(nd, a)]] if (nd, a) in col else 0.0 for a in range(3)] for nd in range(N)]


# ---------------------------------------------------------------------------------------------
# The balanced stress
# ---------------------------------------------------------------------------------------------


def _push(force, moment, y):
    """Three forces at the points ``y``, with the given sum and the given moment about ``y[0]``,
    exactly and with short fractions: two single forces across the face, one along it."""
    d1, d2 = _minus(y[1], y[0]), _minus(y[2], y[0])
    n = _cross(d1, d2)
    z = max(range(3), key=lambda a: abs(n[a]))
    x, w = (z + 1) % 3, (z + 2) % 3
    g = [[Fraction(0)] * 3 for _ in range(3)]
    # About z: one force in the plane; d × h e_w has part z equal to d_x h, d × h e_x to -d_w h.
    _, c, a = max((abs(d[q]), c, q) for c, d in ((1, d1), (2, d2)) for q in (x, w))
    d = d1 if c == 1 else d2
    if a == x:
        g[c][w] = moment[z] / d[x]
    else:
        g[c][x] = -moment[z] / d[w]
    rest = _minus(moment, _cross(d, g[c]))
    # Along z: moments about x and w. For d × h e_z: part x is d_w h, part w is -d_x h.
    g[1][z] = (rest[x] * d2[x] + rest[w] * d2[w]) / -n[z]
    g[2][z] = (rest[x] * d1[x] + rest[w] * d1[w]) / n[z]
    g[0] = [force[q] - g[1][q] - g[2][q] for q in range(3)]
    return g


class _Balance:
    """The tractions of the faces as unknowns, and the balance of each tetrahedron.

    A traction is kept as three point forces per face: with ``w`` the value of ``σ N`` at a corner
    ``x``, the force ``w / 6`` at the point ``(x₁ + x₂ + x₃ + x) / 4``. Together they have the force
    and the moment of the linear traction."""

    def __init__(self, solid):
        self.S = S = solid
        self.sides, self.nodes, self.at = [], [], {}
        for key, sides in sorted(_faces_by_nodes(S.T).items()):
            if len(sides) > 2:
                raise ValueError(f"nodes {key}: {len(sides)} tetrahedra share this face")
            for sg, x in zip((1, -1), sides):
                self.at[x] = (len(self.sides), sg)
            self.sides.append(sides)
            self.nodes.append(key)
        self.y = []
        for key in self.nodes:
            p = [S.P[nd] for nd in key]
            s = [sum(q[j] for q in p) for j in range(3)]
            self.y.append([tuple((s[j] + q[j]) / 4 for j in range(3)) for q in p])
        # Where each corner of a side is in the face's own list.
        self.place = {x: [self.nodes[r].index(S.T[x[0]][j]) for j in _FACE[x[1]]]
                      for x, (r, _) in self.at.items()}
        # A tree of the tetrahedra of each connected part.
        self.parts, self.up = [], {}
        seen = set()
        for root in range(S.n):
            if root in seen:
                continue
            seen.add(root)
            order = [root]
            for k in order:                          # breadth first; it grows as we go
                for i in range(4):
                    r, _ = self.at[(k, i)]
                    for o, io in self.sides[r]:
                        if o not in seen:
                            seen.add(o)
                            self.up[o] = ((o, io), k)
                            order.append(o)
            self.parts.append(order)

    def free(self, x, a):
        """Is part ``a`` of the traction on this side unknown?"""
        return len(self.sides[self.at[x][0]]) == 2 or a in self.S.parts.get(x, ())

    def exact(self, G, b):
        """Make the forces ``G`` (fractions, ``G[face][corner][part]``) balance exactly."""
        S = self.S
        left = []                                    # what each tetrahedron lacks, about the origin
        for k in range(S.n):
            V = S.J[k] / 6
            m = [sum(q[j] for q in S.corner[k]) / 4 for j in range(3)]
            F = [V * v for v in b[k]]
            M = list(_cross(m, F))
            for i in range(4):
                r, sg = self.at[(k, i)]
                for y, g in zip(self.y[r], G[r]):
                    c = _cross(y, g)
                    for j in range(3):
                        F[j] += sg * g[j]
                        M[j] += sg * c[j]
            left.append([-v for v in F + M])
        for order in self.parts:
            self._whole_part(order, G, left)
            for k in reversed(order[1:]):
                x, parent = self.up[k]
                r, sg = self.at[x]
                F, M = left[k][:3], left[k][3:]
                if any(F) or any(M):
                    M0 = [M[j] - c for j, c in enumerate(_cross(self.y[r][0], F))]
                    for g, d in zip(G[r], _push(F, M0, self.y[r])):
                        for j in range(3):
                            g[j] += sg * d[j]
                    for j in range(6):
                        left[parent][j] += left[k][j]
                left[k] = None

    def _whole_part(self, order, G, left):
        """Balance a connected part as a whole, with the forces where it is held."""
        import numpy as np
        from scipy.linalg import qr
        total = [sum(left[k][j] for k in order) for j in range(6)]
        if not any(total):
            return
        cols, name = [], []
        for k in order:
            for i in range(4):
                x = (k, i)
                r, sg = self.at[x]
                if len(self.sides[r]) == 1:
                    for a in sorted(self.S.parts.get(x, ())):
                        for c in range(3):
                            e = [Fraction(int(j == a)) for j in range(3)]
                            cols.append(e + list(_cross(self.y[r][c], e)))
                            name.append((k, r, c, a))
        need = ValueError(f"the part of the solid with tetrahedron {order[0]} is not held well "
                          "enough: it can still move as a rigid body")
        if len(cols) < 6:
            raise need
        A = np.array([[float(v) for v in c] for c in cols]).T
        A[3:] /= max(1e-300, np.abs(A[3:]).max())
        _, R, piv = qr(A, mode="economic", pivoting=True)
        if abs(R[5, 5]) < 1e-9 * abs(R[0, 0]):
            raise need
        pick = [int(p) for p in piv[:6]]
        sol = _solve_exact([[cols[p][j] for p in pick] for j in range(6)], total)
        for p, v in zip(pick, sol):
            k, r, c, a = name[p]
            G[r][c][a] += v                          # a face of the surface: its sign is 1
            push = [v * w for w in cols[p]]
            for j in range(6):
                left[k][j] -= push[j]

    def closest(self, U, b, l, given):  # noqa: E741
        """The forces (floats) with the least energy of the mismatch with ``C ε(u_h) − l``, under
        the balance of every tetrahedron; ``given`` holds those that are known."""
        import numpy as np
        from scipy.sparse import coo_matrix
        from scipy.sparse.linalg import splu
        S, n = self.S, self.S.n
        R = np.zeros((4, 4, 6, 39))
        for row, r in enumerate(_reference()):
            for c, v in r.items():
                R[row // 24, row // 6 % 4, row % 6, c] = float(v)
        X = np.array([[[float(v) for v in p] for p in Q] for Q in S.corner])
        F = np.transpose(X[:, 1:] - X[:, :1], (0, 2, 1))
        J, Fi = np.linalg.det(F), np.linalg.inv(F)
        C = np.array([[[float(v) for v in r] for r in m] for m in S.C])[S.mat]
        Sc = np.linalg.inv(C)
        body = np.array([[float(v) for v in r] for r in b])
        # Voigt's form of σ = F σ̂ Fᵀ / J.
        B = np.zeros((n, 6, 6))
        for v, (r, q) in enumerate(_PAIR):
            for v2, (r2, q2) in enumerate(_PAIR):
                B[:, v, v2] = F[:, r, r2] * F[:, q, q2] + (F[:, r, q2] * F[:, q, r2] if r2 != q2
                                                           else 0)
        B /= J[:, None, None]
        # The stress at the corners of the pieces from the forces g = σ N / 6, and from the load.
        Rw = R[..., :36].reshape(4, 4, 6, 12, 3)
        T = 6 * np.einsum("nvw,scwxa,nab->nscvxb", B, Rw, Fi, optimize=True).reshape(n, 4, 4, 6, 36)
        s0 = np.einsum("nvw,scwa,na->nscv", B, R[..., 36:],
                       -J[:, None] * np.einsum("nab,nb->na", Fi, body), optimize=True)
        # Unknowns of each tetrahedron: global index, sign; or a known value.
        idx = np.full((n, 36), -1)
        sgn, known = np.zeros((n, 36)), np.zeros((n, 36))
        col = {}
        for (k, i), (r, sg) in self.at.items():
            for c in range(3):
                place = self.place[(k, i)][c]
                for a in range(3):
                    e = 9 * i + 3 * c + a
                    if self.free((k, i), a):
                        idx[k, e] = col.setdefault((r, place, a), len(col))
                        sgn[k, e] = sg
                    else:
                        known[k, e] = float(given[r][place][a])
        s0 = s0 + np.einsum("nscve,ne->nscv", T, known, optimize=True)
        ue = np.array([[[float(U[nd][a]) for a in range(3)] for nd in t] for t in S.T])
        H = np.einsum("nca,ncb->nab", ue[:, 1:] - ue[:, :1], Fi, optimize=True)
        eps = np.stack([H[:, 0, 0], H[:, 1, 1], H[:, 2, 2], H[:, 1, 2] + H[:, 2, 1],
                        H[:, 0, 2] + H[:, 2, 0], H[:, 0, 1] + H[:, 1, 0]], axis=1)
        goal = np.einsum("nvw,nw->nv", C, eps) - np.array([[float(v) for v in r] for r in l])
        s0 = s0 - goal[:, None, None, :]
        # The energy: ∫ τ · S τ on a piece of six times its volume J / 4 is
        # J / 480 (Σ_c τ_c · S τ_c + (Σ_c τ_c) · S (Σ_c τ_c)).
        w = J / 480
        Ts, ss = T.sum(axis=2), s0.sum(axis=2)
        ST = np.einsum("nvw,nscwe->nscve", Sc, T, optimize=True)
        STs = np.einsum("nvw,nswe->nsve", Sc, Ts, optimize=True)
        K = (np.einsum("nscve,nscvf->nef", T, ST, optimize=True) +
             np.einsum("nsve,nsvf->nef", Ts, STs, optimize=True)) * w[:, None, None]
        h = -(np.einsum("nscve,nscv->ne", ST, s0, optimize=True) +
              np.einsum("nsve,nsv->ne", STs, ss, optimize=True)) * w[:, None]
        # The balance: force, and moment about the centre over the size.
        mid = X.mean(axis=1)
        size = np.cbrt(J)
        D = np.zeros((n, 6, 36))
        for i in range(4):
            p = X[:, list(_FACE[i])]
            y = (p.sum(axis=1)[:, None] + p) / 4 - mid[:, None]
            for c in range(3):
                e = 9 * i + 3 * c
                for a in range(3):
                    D[:, a, e + a] = 1
                    q, r = (a + 1) % 3, (a + 2) % 3  # y × e_a = y_r e_q - y_q e_r
                    D[:, 3 + q, e + a] = y[:, c, r] / size
                    D[:, 3 + r, e + a] = -y[:, c, q] / size
        rb = -np.einsum("nqe,ne->nq", D, known)
        rb[:, :3] -= (J / 6)[:, None] * body
        m = len(col)
        K = K * sgn[:, :, None] * sgn[:, None, :]
        D = D * sgn[:, None, :]
        scale = np.abs(K[:, range(36), range(36)]).max()
        rhs = np.zeros(m + 6 * n)
        on = idx >= 0
        np.add.at(rhs, idx[on], (h * sgn)[on] / scale)
        rhs[m:] = rb.reshape(-1)
        pair = on[:, :, None] & on[:, None, :]
        ii = np.broadcast_to(idx[:, :, None], K.shape)[pair]
        jj = np.broadcast_to(idx[:, None, :], K.shape)[pair]
        bal = np.broadcast_to(m + np.arange(6 * n).reshape(n, 6, 1), D.shape)
        who = np.broadcast_to(idx[:, None, :], D.shape)
        ok = (D != 0) & (who >= 0)
        A = coo_matrix((np.concatenate([K[pair] / scale, D[ok], D[ok]]),
                        (np.concatenate([ii, bal[ok], who[ok]]),
                         np.concatenate([jj, who[ok], bal[ok]]))),
                       (m + 6 * n, m + 6 * n)).tocsc()
        with _one_thread():
            try:
                sol = splu(A).solve(rhs)
            except RuntimeError as e:                # an exactly singular matrix
                raise ValueError("no balanced stress: the solid, or a part of it, is not held "
                                 "well enough and can still move as a rigid body") from e
        return {key: float(sol[c]) for key, c in col.items()}

    def stress(self, U, b, l, forces, digits):  # noqa: E741
        """A balanced stress close to ``C ε(u_h)``: for each tetrahedron and each of its pieces, six
        numbers at each corner. ``U``, ``b``, ``l`` and ``forces`` are fractions."""
        S = self.S
        G = [[[Fraction(0)] * 3 for _ in range(3)] for _ in self.sides]
        for x, f in forces.items():
            r, _ = self.at[x]
            for c in range(3):
                G[r][c] = [v / 3 for v in f]
        val = self.closest(U, b, l, G)
        if digits is None:
            top = max([abs(v) for v in val.values()] + [0.0])
            digits = _KEEP - math.ceil(math.log10(top)) if top > 0 else 0
        for (r, c, a), v in val.items():
            G[r][c][a] = Fraction(round(v * 10.0 ** digits)) / Fraction(10) ** digits
        self.exact(G, b)
        out = []
        for k in range(S.n):
            w = []
            for i in range(4):
                r, sg = self.at[(k, i)]
                w += [[6 * sg * v for v in G[r][c]] for c in self.place[(k, i)]]
            rho = _element_stress(S.corner[k], S.J[k], w, [-v for v in b[k]])
            out.append([[[v + x for v, x in zip(at, l[k])] for at in piece] for piece in rho])
        return out

    def eta2(self, U, stress):
        """The bound ``Σ ∫ (σ − C ε(u_h)) · S (σ − C ε(u_h))`` (floats)."""
        import numpy as np
        S = self.S
        Sc = np.linalg.inv(np.array([[[float(v) for v in r] for r in m] for m in S.C]))[S.mat]
        want = np.array([[float(v) for v in _matvec(S.C[S.mat[k]], self.strain(U, k))]
                         for k in range(S.n)])
        t = np.array([[[[float(v) for v in at] for at in p] for p in s] for s in stress])
        t = t - want[:, None, None, :]
        s = t.sum(axis=2)
        J = np.array([float(v) for v in S.J])
        return float((J / 480 * (np.einsum("nscv,nvw,nscw->n", t, Sc, t, optimize=True) +
                                 np.einsum("nsv,nvw,nsw->n", s, Sc, s, optimize=True))).sum())

    def strain(self, U, k):
        S = self.S
        return _strain(S.corner[k], S.J[k], [U[nd] for nd in S.T[k]])


def _matvec(C, e):
    return [sum(c * x for c, x in zip(row, e) if c) for row in C]


def _solve_exact(A, b):
    """Solve a small system in fractions."""
    n = len(b)
    M = [list(r) + [v] for r, v in zip(A, b)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c])
        M[c], M[p] = M[p], M[c]
        M[c] = [v / M[c][c] for v in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [v - f * w for v, w in zip(M[r], M[c])]
    return [r[n] for r in M]


# ---------------------------------------------------------------------------------------------
# The certificate
# ---------------------------------------------------------------------------------------------


def _bound(eta2):
    """A short fraction a little above the square root of ``eta2``, and above 0."""
    v = max(math.sqrt(max(eta2, 0.0)) * (1 + _TOL_MARGIN), _TOL_LEAST)
    return Fraction(math.ceil(v * 10.0 ** (6 - math.floor(math.log10(v))))) / \
        Fraction(10) ** (6 - math.floor(math.log10(v)))


def _rows(value, table, n, m):
    """One row of ``m`` fractions per tetrahedron."""
    if table is not None:
        if len(table) != n or any(len(r) != m for r in table):
            raise ValueError(f"need {n} rows (one per tetrahedron) of {m} numbers")
        return [[_fr(v) for v in r] for r in table]
    return [[_fr(v) for v in value]] * n


def _materials(C, materials):
    if (C is None) == (materials is None):
        raise ValueError("give either C (one stiffness) or materials (a list, with material)")
    return [C] if materials is None else materials


def _rounded(U, held, digits):
    """Node displacements as short fractions, with the fixed ones exact."""
    if digits is None:
        top = max(abs(float(v)) for u in U for v in u)
        digits = _KEEP - math.ceil(math.log10(top)) if top > 0 else 0
    unit = Fraction(10) ** digits
    return [[held[(nd, a)] if (nd, a) in held else
             Fraction(v) if isinstance(v, (int, Fraction)) else round(Fraction(v) * unit) / unit
             for a, v in enumerate(u)] for nd, u in enumerate(U)]


def elastic_tet_fem(*, nodes, tetrahedra, fixed, C=None, materials=None, material=None,
                    forces=None, b=(0, 0, 0), b_cells=None, prestress=None):
    """Linear finite elements for 3D elasticity. ``C`` is the stiffness (six rows of six;
    ``elastic_isotropic`` gives it), or ``materials`` a list of them and ``material`` the one of
    each tetrahedron. ``fixed`` and ``forces`` say what the surface does (see the module's
    docstring). ``b`` is the load per unit of volume (``b_cells``: per tetrahedron), ``prestress``
    six numbers ``l`` per tetrahedron (``C α T`` for a part heated by ``T``). Returns the
    displacement at each node (floats)."""
    S = _Solid(nodes, tetrahedra, _materials(C, materials), material, fixed)
    return S.fem(_held(S.P, S.T, S.fixed), _rows(b, b_cells, S.n, 3),
                 _rows((0,) * 6, prestress, S.n, 6), S.check_forces(forces, "forces"))


def elastic_tet_error_certificate(*, nodes, tetrahedra, U, fixed, C=None, materials=None,
                                  material=None, forces=None, b=(0, 0, 0), b_cells=None,
                                  prestress=None, tol=None, digits=None, node_digits=9) -> dict:
    """An ``elastic-tet-error`` certificate for 3D elasticity, from the displacements ``U`` of a
    linear finite element solution at the nodes (``elastic_tet_fem`` gives them, or any other
    solver). The other arguments are those of ``elastic_tet_fem``; every face on the surface that
    is neither in ``fixed`` nor in ``forces`` is written as free.

    The certificate is on the mesh with each tetrahedron cut into four: piece ``i`` of tetrahedron
    ``k`` is tetrahedron ``4 k + i``, and its face ``i`` is face ``i`` of the whole. Needs numpy and
    scipy, for the balanced stress (see the module's docstring). On a machine with many processors,
    install ``threadpoolctl`` or set ``OPENBLAS_NUM_THREADS=1``: it is much faster.

    Node coordinates given as floats are rounded to ``node_digits`` decimals, displacements and
    tractions to ``digits`` (by default, nine digits of the largest). ``tol`` defaults to the bound
    found, rounded up."""
    S = _Solid(nodes, tetrahedra, _materials(C, materials), material, fixed, node_digits)
    if len(U) != len(S.P):
        raise ValueError(f"need one displacement per node ({len(S.P)}), got {len(U)}")
    forces = S.check_forces(forces, "forces")
    B, L = _rows(b, b_cells, S.n, 3), _rows((0,) * 6, prestress, S.n, 6)
    Uq = _rounded(U, _held(S.P, S.T, S.fixed), digits)
    M = _Balance(S)
    stress = M.stress(Uq, B, L, forces, digits)
    if tol is None:
        tol = _bound(M.eta2(Uq, stress))
    cert = {"kind": "elastic-tet-error",
            "nodes": [[_rat(v) for v in p] for p in S.P + _centres(S, S.P)],
            "tetrahedra": [[len(S.P) + k if c == i else t[c] for c in range(4)]
                           for k, t in enumerate(S.T) for i in range(4)],
            "materials": [[[_rat(v) for v in r] for r in m] for m in S.C],
            "u": [[_rat(v) for v in u] for u in Uq + _centres(S, Uq)],
            "stress": _stress_rows(stress),
            "fixed": [], "tol": _rat(_fr(tol))}
    for g in S.fixed:
        e = {"faces": [_piece(x) for x in g["faces"]], "parts": g["parts"]}
        if any(g["value"]):
            e["value"] = [_rat(v) for v in g["value"]]
        if any(any(r) for r in g["slope"]):
            e["slope"] = [[_rat(v) for v in r] for r in g["slope"]]
        cert["fixed"].append(e)
    if forces:
        cert["forces"] = [{"face": _piece(x), "value": [_rat(v) for v in f]}
                          for x, f in sorted(forces.items())]
    free = [x for x in S.surface if x not in S.parts and x not in forces]
    if free:
        cert["free"] = [_piece(x) for x in free]
    if any(S.mat):
        cert["material"] = [j for j in S.mat for _ in range(4)]
    if any(r != B[0] for r in B):
        cert["bCells"] = [[_rat(v) for v in r] for r in B for _ in range(4)]
    elif any(B[0]):
        cert["b"] = [_rat(v) for v in B[0]]
    if any(any(r) for r in L):
        cert["prestress"] = [[_rat(v) for v in r] for r in L for _ in range(4)]
    return cert


def _centres(S, values):
    """The mean of node values over each tetrahedron: the value at its centre."""
    return [tuple(sum(values[nd][j] for nd in t) / 4 for j in range(3)) for t in S.T]


def _piece(x):
    return [4 * x[0] + x[1], x[1]]


def _stress_rows(stress):
    return [[[_rat(v) for v in at] for at in piece] for s in stress for piece in s]


def elastic_tet_goal(cert, *, volume_weight=None, strain_weight=None, stress_weight=None,
                     face_weight=None, digits=None) -> dict:
    """The certificate ``cert`` of ``elastic_tet_error_certificate`` with a quantity of interest and
    its proved range:

    ``Σ ∫ (volume_weight · u + strain_weight · ε(u) + stress_weight · σ)`` over the tetrahedra, with
    ``σ = C ε(u) − prestress``, plus each vector of ``face_weight`` times the average of ``u`` on
    its face.

    The weights are on the mesh **before** the cut into four, as for the other functions: lists with
    one row per tetrahedron (three, six and six numbers), and a dict ``{face: (wx, wy, wz)}`` for
    faces of the surface, 0 along the fixed parts. For the average displacement along ``z`` of a
    surface, use ``elastic_tet_spread(nodes, tetrahedra, faces, (0, 0, 1))``; for the average
    ``σ_xx`` over some tetrahedra, ``stress_weight = (1 / volume, 0, 0, 0, 0, 0)`` on them and 0
    elsewhere, with ``volume`` their total volume.

    It solves the dual problem (the load is the quantity of interest), builds its balanced stress
    and computes the range: the estimate plus or minus the product of the two bounds."""
    S, U = _solid_of(cert)
    n = S.n
    WB = _rows((0,) * 3, volume_weight, n, 3)
    WE = _rows((0,) * 6, strain_weight, n, 6)
    WS = _rows((0,) * 6, stress_weight, n, 6)
    WF = S.check_forces(face_weight, "face_weight")
    WL = [[e + s for e, s in zip(WE[k], _matvec(S.C[S.mat[k]], WS[k]))] for k in range(n)]
    B = _whole_rows(cert, "bCells", "b", n, 3)
    L = _whole_rows(cert, "prestress", None, n, 6)
    forces = {(e["face"][0] // 4, e["face"][1]): [read_fraction(v) for v in e["value"]]
              for e in cert.get("forces", [])}
    held = {key: Fraction(0) for key in _held(S.P, S.T, S.fixed)}
    Z = _rounded(S.fem(held, WB, WL, WF), held, digits)
    M = _Balance(S)
    stress = M.stress(Z, WB, WL, WF, digits)
    tol_dual = _bound(M.eta2(Z, stress))
    shares = []
    for k in range(n):
        V, t = S.J[k] / 6, S.T[k]
        eu, ez = M.strain(U, k), M.strain(Z, k)
        mean = [[sum(v[nd][a] for nd in t) / 4 for a in range(3)] for v in (U, Z)]
        shares.append(V * (_sum(WB[k], mean[0]) + _sum(WL[k], eu) + _sum(B[k], mean[1]) +
                           _sum(L[k], ez) - _sum(eu, _matvec(S.C[S.mat[k]], ez)) -
                           _sum(WS[k], L[k])))
    for loads, v in ((forces, Z), (WF, U)):
        for (k, i), f in loads.items():
            shares.append(sum(f[a] * sum(v[S.T[k][j]][a] for j in _FACE[i]) for a in range(3)) / 3)
    est = sum(shares)
    half = read_fraction(cert["tol"]) * tol_dual
    room = (sum(abs(v) for v in shares) + half) / 10 ** 12      # the checker rounds each share
    places = 9 - math.ceil(math.log10(max(float(half), 1e-300)))
    unit = Fraction(10) ** max(places, 0)
    goal = {"z": [[_rat(v) for v in z] for z in Z + _centres(S, Z)],
            "stress": _stress_rows(stress), "tol": _rat(tol_dual),
            "lo": _rat(Fraction(math.floor((est - half - room) * unit)) / unit),
            "hi": _rat(Fraction(math.ceil((est + half + room) * unit)) / unit)}
    for key, W in (("volumeWeight", WB), ("strainWeight", WE), ("stressWeight", WS)):
        if any(any(r) for r in W):
            goal[key] = [[_rat(v) for v in r] for r in W for _ in range(4)]
    if WF:
        goal["faceWeight"] = [{"face": _piece(x), "value": [_rat(v) for v in f]}
                              for x, f in sorted(WF.items())]
    return dict(cert, goal=goal)


def _sum(p, q):
    return sum(x * y for x, y in zip(p, q) if x and y)


def _whole_rows(cert, table, one, n, m):
    """The rows of a table of the cut mesh, one per whole tetrahedron."""
    if table in cert:
        return [[read_fraction(v) for v in cert[table][4 * k]] for k in range(n)]
    return [[read_fraction(v) for v in cert.get(one, [0] * m)]] * n


def _solid_of(cert):
    """The mesh before the cut into four, and the node displacements, from a certificate."""
    T = cert["tetrahedra"]
    n = len(T) // 4
    whole = [[T[4 * k + 1][0]] + T[4 * k][1:] for k in range(n)]
    count = len(cert["nodes"]) - n
    if len(T) != 4 * n or any(T[4 * k + i] != [count + k if c == i else whole[k][c]
                                               for c in range(4)]
                              for k in range(n) for i in range(4)):
        raise ValueError("the certificate must come from elastic_tet_error_certificate")
    fixed = [dict(faces=[(x[0] // 4, x[1]) for x in g["faces"]], parts=g["parts"],
                  value=[read_fraction(v) for v in g.get("value", (0, 0, 0))],
                  slope=[[read_fraction(v) for v in r] for r in g.get("slope", ((0, 0, 0),) * 3)])
             for g in cert["fixed"]]
    nodes = [tuple(read_fraction(v) for v in p) for p in cert["nodes"][:count]]
    mats = [[[read_fraction(v) for v in r] for r in m] for m in cert["materials"]]
    S = _Solid(nodes, whole, mats, cert["material"][::4] if "material" in cert else None, fixed)
    return S, [[read_fraction(v) for v in u] for u in cert["u"][:count]]
