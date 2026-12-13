"""Space frames (three dimensions) and the ``space-frame`` certificate.

A frame is a list of node coordinates ``(x, y, z)`` and of ``SpaceMember`` objects: straight
members joined rigidly at their ends, with stiffnesses, strengths and the direction of the
cross-section's second axis ``orient`` (for example the direction of the web; any vector that is
not along the member: the part along the member is removed exactly). Loads act at nodes: six
numbers each (forces along x, y, z, then moments about x, y, z); a support is six flags.

``space_frame_certificate`` computes the elastic state (linear, first order) in floating point,
or takes the member end forces of another program (``forces=``), and turns them into a
certificate in which every member and every node balances **exactly**: each member's end moment
at its end is set from its force and its start moment, and what is left at each node by rounding
is carried along a tree of members to a support (or, for small frames without a fully fixed
support, removed by an exact solve). The Lean checker then proves equilibrium and the strength
of every member everywhere along it (``Englib.Civil.Frame.Space``).
"""

from __future__ import annotations

import math
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

from ._common import _rat, gauss_solve

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "SpaceMember",
    "space_frame_certificate",
]

#: Rounding of forces and moments taken from floating point: the largest denominator kept.
FORCE_DENOMINATOR = 10 ** 9
#: Member end forces from another program must balance the member to this fraction of their
#: size: more means loads along the member, which the model does not have, or other axes.
CONSISTENCY_TOL = 1e-6
#: Decimals of the bounds of the axial force and of the bending moments (rounded up).
BOUND_DIGITS = 6
#: A frame with at most this many free directions may be solved exactly when no tree of members
#: reaches a fully fixed support from every node.
EXACT_DOFS_LIMIT = 240


@dataclass
class SpaceMember:
    """A straight member from node ``u`` to node ``v``.

    ``orient``: the second axis ``e₂`` of its cross-section (any vector not along the member).
    Stiffnesses: ``ea`` (axial), ``gj`` (torsion), ``ei2`` and ``ei3`` (bending about ``e₂``
    and about ``e₃ = d × e₂``). Strengths: ``axial``, ``shear2``, ``shear3``, ``torsion``,
    ``bending2`` and ``bending3``. With ``orient`` along the web of an I-section, ``e₂`` is the
    weak axis and ``e₃`` the strong one. The stiffnesses are used only to compute the state;
    the strengths go into the certificate."""

    u: int
    v: int
    orient: Sequence
    ea: Fraction
    gj: Fraction
    ei2: Fraction
    ei3: Fraction
    axial: Fraction
    shear2: Fraction
    shear3: Fraction
    torsion: Fraction
    bending2: Fraction
    bending3: Fraction


def _dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def _axes(xyz, mb: SpaceMember):
    """The member's extent ``d`` and its axes ``e₂`` (``orient`` made exactly perpendicular)
    and ``e₃ = d × e₂``."""
    d = [xyz[mb.v][k] - xyz[mb.u][k] for k in range(3)]
    l2 = _dot(d, d)
    if l2 == 0:
        raise ValueError(f"member {mb.u}-{mb.v} has no length")
    o = [Fraction(x) for x in mb.orient]
    e2 = [o[k] - _dot(o, d) / l2 * d[k] for k in range(3)]
    if _dot(e2, e2) == 0:
        raise ValueError(f"member {mb.u}-{mb.v}: orient is along the member")
    return d, e2, _cross(d, e2)


def _member_matrices(xyz, mb: SpaceMember):
    """``B`` (12 × 6): the end forces on the member (force and moment at its start, then at its
    end, global axes) for each of its six basic forces (axial ``a``, torsion ``τ``, bending
    ``β`` about ``e₂`` and ``e₃`` at each end), so that the member always balances; and the
    basic stiffness ``k`` (6 × 6, floats)."""
    d, e2, e3 = _axes(xyz, mb)
    l2 = _dot(d, d)
    cols = []
    # moments at start and end for each basic force, then f = (a d + (ms + me) × d) / |d|²
    for a, ms, me in [(1, [0] * 3, [0] * 3),
                      (0, [-x for x in d], d),
                      (0, e2, [0] * 3), (0, e3, [0] * 3),
                      (0, [0] * 3, e2), (0, [0] * 3, e3)]:
        c = [ms[k] + me[k] for k in range(3)]
        cd = _cross(c, d)
        f = [(a * d[k] + cd[k]) / l2 for k in range(3)]
        cols.append([*f, *ms, *[-x for x in f], *me])
    B = [[cols[c][r] for c in range(6)] for r in range(12)]
    L = math.sqrt(float(l2))
    n2, n3 = float(_dot(e2, e2)), float(_dot(e3, e3))
    k = [[0.0] * 6 for _ in range(6)]
    k[0][0] = float(mb.ea) * L
    k[1][1] = float(mb.gj) / L ** 3
    for (s, e), ei, nn in (((2, 4), float(mb.ei2), n2), ((3, 5), float(mb.ei3), n3)):
        c = ei / (L * nn)
        k[s][s] = k[e][e] = 4 * c
        k[s][e] = k[e][s] = 2 * c
    return B, k, d, e2, e3


def _float_solve(A, b):
    """Solve a dense system in floats (numpy when installed); the result is not trusted."""
    from .tri import _solve
    return _solve(A, b)


def _bound_up(x: Fraction) -> Fraction:
    """A decimal with ``BOUND_DIGITS`` decimals, larger than the square root of ``x >= 0``."""
    s = 10 ** BOUND_DIGITS
    return Fraction(math.isqrt(math.ceil(x * s * s)) + 1, s)


def _frac(x: float) -> Fraction:
    return Fraction(x).limit_denominator(FORCE_DENOMINATOR)


def space_frame_certificate(coords, members: Sequence[SpaceMember], loads: dict, supports: dict,
                            forces: Sequence[Sequence] | None = None) -> dict:
    """A ``space-frame`` certificate.

    ``loads`` maps a node to six numbers (forces along x, y, z, moments about x, y, z) and
    ``supports`` maps a node to six flags (restrained or not, same order). Without ``forces``,
    the elastic state (linear, first order) is computed here in floating point. With
    ``forces``, each member's twelve end forces from another program, in the order of an
    element's global resisting force vector (force and moment at its start node, then at its
    end node, global axes: the forces that add up to the loads at the nodes), are used instead.
    Either way, equilibrium is then made exact (see the module's description); the strength is
    checked by Lean, not here.

    Raises ``ValueError`` when the frame cannot carry the loads elastically (a mechanism), when
    given end forces do not balance their member, or when the exact repair is not possible."""
    xyz = [[Fraction(c) for c in p] for p in coords]
    n, m = len(xyz), len(members)
    P = [[Fraction(0)] * 6 for _ in range(n)]
    for i, row in loads.items():
        P[i] = [Fraction(x) for x in row]
    fixed = {(i, k) for i, flags in supports.items() for k in range(6) if flags[k]}
    mats = [_member_matrices(xyz, mb) for mb in members]
    f, ms = [], []
    if forces is None:
        free = [(i, k) for i in range(n) for k in range(6) if (i, k) not in fixed]
        idx = {dof: r for r, dof in enumerate(free)}
        K = [[0.0] * len(free) for _ in free]
        for mb, (B, k, *_r) in zip(members, mats):
            dofs = [(mb.u, c) for c in range(6)] + [(mb.v, c) for c in range(6)]
            Bf = [[float(x) for x in row] for row in B]
            kb = [[sum(k[a][c] * Bf[r][c] for c in range(6)) for r in range(12)]
                  for a in range(6)]
            for r in range(12):
                if dofs[r] not in idx:
                    continue
                for c in range(12):
                    if dofs[c] in idx:
                        K[idx[dofs[r]]][idx[dofs[c]]] += sum(Bf[r][a] * kb[a][c]
                                                             for a in range(6))
        try:
            U = _float_solve(K, [float(P[i][k]) for i, k in free])
        except (ValueError, ZeroDivisionError, ArithmeticError) as e:
            raise ValueError(f"the frame is a mechanism (its stiffness is singular): {e}")
        disp = {dof: U[r] for dof, r in idx.items()}
        for mb, (B, k, *_r) in zip(members, mats):
            dofs = [(mb.u, c) for c in range(6)] + [(mb.v, c) for c in range(6)]
            u = [disp.get(dof, 0.0) for dof in dofs]
            v = [sum(float(B[r][a]) * u[r] for r in range(12)) for a in range(6)]
            q = [sum(k[a][c] * v[c] for c in range(6)) for a in range(6)]
            end = [sum(float(B[r][a]) * q[a] for a in range(6)) for r in range(12)]
            f.append([_frac(x) for x in end[0:3]])
            ms.append([_frac(x) for x in end[3:6]])
    else:
        if len(forces) != m:
            raise ValueError(f"forces: {len(forces)} rows for {m} members")
        for j, (row, (B, k, d, *_r)) in enumerate(zip(forces, mats)):
            row = [float(x) for x in row]
            fs, mst, fe, met = row[0:3], row[3:6], row[6:9], row[9:12]
            fj = [(fs[c] - fe[c]) / 2 for c in range(3)]
            df = _cross([float(x) for x in d], fj)
            gap = max(abs(mst[c] + met[c] - df[c]) for c in range(3))
            scale = max(1.0, *map(abs, row), *map(abs, df))
            if gap > CONSISTENCY_TOL * scale or max(abs(fs[c] + fe[c]) for c in range(3)) > \
                    CONSISTENCY_TOL * scale:
                raise ValueError(f"forces[{j}]: the end forces of member {members[j].u}-"
                                 f"{members[j].v} do not balance it (off by {gap:.3g}): loads "
                                 "along a member are not covered (put a node where a load "
                                 "acts), or the forces are not in global axes")
            f.append([_frac(x) for x in fj])
            ms.append([_frac(x) for x in mst])
    # the end moment that makes each member balance exactly
    me = [[_cross(mats[j][2], f[j])[c] - ms[j][c] for c in range(3)] for j in range(m)]
    reaction = _repair(xyz, members, mats, P, fixed, f, ms, me)
    return _certificate(xyz, members, mats, P, reaction, supports, f, ms, me)


def _taken(members, n, f, ms, me):
    """What the members take at each node (six components)."""
    T = [[Fraction(0)] * 6 for _ in range(n)]
    for j, mb in enumerate(members):
        for c in range(3):
            T[mb.u][c] += f[j][c]
            T[mb.u][3 + c] += ms[j][c]
            T[mb.v][c] -= f[j][c]
            T[mb.v][3 + c] += me[j][c]
    return T


def _repair(xyz, members, mats, P, fixed, f, ms, me):
    """Make every node balance exactly; return the reactions. Each node's leftover (load minus
    what the members take), in the directions that no support restrains, is moved by the member
    towards a node restrained in all six directions (tree found from those nodes, leaves first);
    a member can carry any force and moment to its other end and still balance. Restrained
    directions take their leftover as a reaction."""
    n = len(xyz)
    roots = [i for i in range(n) if all((i, k) in fixed for k in range(6))]
    adj = [[] for _ in range(n)]
    for j, mb in enumerate(members):
        adj[mb.u].append(j)
        adj[mb.v].append(j)
    parent = {i: None for i in roots}
    order = []
    queue = deque(roots)
    while queue:
        i = queue.popleft()
        order.append(i)
        for j in adj[i]:
            o = members[j].v if members[j].u == i else members[j].u
            if o not in parent:
                parent[o] = j
                queue.append(o)
    if len(parent) < n:
        lost = min(set(range(n)) - set(parent))
        return _repair_exact(xyz, members, mats, P, fixed, f, ms, me, lost)
    T = _taken(members, n, f, ms, me)
    R = [[P[i][c] - T[i][c] for c in range(6)] for i in range(n)]
    reaction = [[Fraction(0)] * 6 for _ in range(n)]
    for i in reversed(order):
        j = parent[i]
        for c in range(6):
            if (i, c) in fixed:
                reaction[i][c] = -R[i][c]
                R[i][c] = Fraction(0)
        if j is None:
            continue
        d = mats[j][2]
        rf, rm = R[i][0:3], R[i][3:6]
        if members[j].u == i:          # node i is the start: add (rf, rm) there
            df, dms = rf, rm
            dme = [_cross(d, df)[c] - dms[c] for c in range(3)]
            other, give = members[j].v, [*[-x for x in df], *dme]
        else:                          # node i is the end: its share is (−f, me)
            df, dme = [-x for x in rf], rm
            dms = [_cross(d, df)[c] - dme[c] for c in range(3)]
            other, give = members[j].u, [*df, *dms]
        for c in range(3):
            f[j][c] += df[c]
            ms[j][c] += dms[c]
            me[j][c] += dme[c]
        for c in range(6):
            R[other][c] -= give[c]
        R[i] = [Fraction(0)] * 6
    return reaction


def _repair_exact(xyz, members, mats, P, fixed, f, ms, me, lost):
    """Exact elastic solve (small frames without a tree to a fully fixed support)."""
    n = len(xyz)
    free = [(i, k) for i in range(n) for k in range(6) if (i, k) not in fixed]
    if len(free) > EXACT_DOFS_LIMIT:
        raise ValueError(f"node {lost} is not connected to a support restrained in all six "
                         f"directions, and the frame has {len(free)} free directions (more "
                         f"than {EXACT_DOFS_LIMIT} for an exact solve): fix one support fully")
    idx = {dof: r for r, dof in enumerate(free)}
    K = [[Fraction(0)] * len(free) for _ in free]
    parts = []
    for mb, (B, k, *_r) in zip(members, mats):
        kq = [[_frac(x) for x in row] for row in k]
        dofs = [(mb.u, c) for c in range(6)] + [(mb.v, c) for c in range(6)]
        kb = [[sum(kq[a][c] * B[r][c] for c in range(6)) for r in range(12)] for a in range(6)]
        for r in range(12):
            for c in range(12):
                if dofs[r] in idx and dofs[c] in idx:
                    K[idx[dofs[r]]][idx[dofs[c]]] += sum(B[r][a] * kb[a][c] for a in range(6))
        parts.append((B, kb, dofs))
    U = gauss_solve(K, [P[i][k] for i, k in free])
    disp = {dof: U[r] for dof, r in idx.items()}
    for j, (B, kb, dofs) in enumerate(parts):
        q = [sum(kb[a][c] * disp.get(dofs[c], 0) for c in range(12)) for a in range(6)]
        end = [sum(B[r][a] * q[a] for a in range(6)) for r in range(12)]
        f[j], ms[j], me[j] = end[0:3], end[3:6], end[9:12]
    T = _taken(members, n, f, ms, me)
    return [[T[i][c] - P[i][c] if (i, c) in fixed else Fraction(0) for c in range(6)]
            for i in range(n)]


def _certificate(xyz, members, mats, P, reaction, supports, f, ms, me):
    out = []
    for j, (mb, (_B, _k, d, e2, e3)) in enumerate(zip(members, mats)):
        def size(vs, e):
            return _bound_up(max(_dot(v, e) ** 2 for v in vs) / _dot(e, e))
        data = {"axial": mb.axial, "shear2": mb.shear2, "shear3": mb.shear3,
                "torsion": mb.torsion, "bending2": mb.bending2, "bending3": mb.bending3,
                "boundN": size([f[j]], d), "bound2": size([ms[j], me[j]], e2),
                "bound3": size([ms[j], me[j]], e3)}
        out.append({"u": mb.u, "v": mb.v, "orient": [_rat(x) for x in e2],
                    "f": [_rat(x) for x in f[j]], "ms": [_rat(x) for x in ms[j]],
                    "me": [_rat(x) for x in me[j]],
                    **{k: _rat(Fraction(x)) for k, x in data.items()}})
    return {"kind": "space-frame", "coords": [[_rat(c) for c in p] for p in xyz],
            "loads": [[_rat(x) for x in row] for row in P],
            "reactions": [[_rat(x) for x in row] for row in reaction],
            "supports": [{"node": i, "restrained": [bool(x) for x in flags]}
                         for i, flags in supports.items()],
            "members": out}
