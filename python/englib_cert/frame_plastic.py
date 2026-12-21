"""Plastic collapse of plane frames: ``frame-collapse`` certificates.

A linear program (SciPy's HiGHS) finds the largest factor of a load pattern that forces within
the strengths can balance (linear interaction of axial force and bending at both ends of every
member, and shear). Its solution is made exact: the load factor is lowered a little, and the
forces are solved again with fractions so that every member and every node balances exactly.
The multipliers of the node balances are a collapse mechanism, whose factor the checker
computes: the two bracket the collapse factor of the rigid, perfectly plastic frame.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

from ._common import _rat, _root_up, gauss_solve

__all__ = ["PlasticMember", "frame_collapse", "frame_collapse_certificate",
           "frame_ductile_certificate", "frame_removal_certificate", "removal_scenario"]


@dataclass(frozen=True)
class PlasticMember:
    """A straight member from node ``u`` to node ``v``, with its strengths in axial force,
    shear and bending (consistent units)."""

    u: int
    v: int
    axial: Fraction
    shear: Fraction
    bending: Fraction


def _geometry(xy, mb):
    dx, dy = xy[mb.v][0] - xy[mb.u][0], xy[mb.v][1] - xy[mb.u][1]
    l2 = dx * dx + dy * dy
    if l2 == 0:
        raise ValueError(f"member {mb.u}-{mb.v} has no length")
    return dx, dy, l2


def _columns(xy, members, n):
    """For every member, its contributions to the 3n node balances, per unit of its three
    unknowns ``(a, ms, me)``, with ``a = fx dx + fy dy``:
    ``fx = (a dx - (ms + me) dy) / L²`` and ``fy = (a dy + (ms + me) dx) / L²``."""
    cols = []
    for mb in members:
        dx, dy, l2 = _geometry(xy, mb)
        s, e = 3 * mb.u, 3 * mb.v
        ca = {s: dx / l2, s + 1: dy / l2, e: -dx / l2, e + 1: -dy / l2}
        cm = {s: -dy / l2, s + 1: dx / l2, e: dy / l2, e + 1: -dx / l2}
        cs = dict(cm)
        cs[s + 2] = cs.get(s + 2, 0) + 1
        ce = dict(cm)
        ce[e + 2] = ce.get(e + 2, 0) + 1
        cols += [ca, cs, ce]
    return cols


def frame_collapse(coords, members: Sequence[PlasticMember], loads: dict, supports: dict,
                   margin=Fraction(1, 10**6), mechanism: bool = True):
    """Bracket the collapse factor of a load pattern. ``loads`` maps a node to ``(horizontal,
    vertical, anticlockwise moment)``, ``supports`` a node to three flags (horizontal,
    vertical, rotation). Returns ``(factor, forces, reactions, motion)``: exact forces
    ``(fx, fy, ms, me)`` per member in equilibrium with ``factor`` times the pattern, the
    reactions, and a mechanism (velocities per node). Needs NumPy and SciPy."""
    import numpy as np
    from scipy.linalg import qr
    from scipy.optimize import linprog

    xy = [(Fraction(x), Fraction(y)) for x, y in coords]
    n, m = len(xy), len(members)
    P = [Fraction(0)] * (3 * n)
    for i, row in loads.items():
        for k, x in enumerate(row):
            P[3 * i + k] = Fraction(x)
    fixed = {3 * i + k for i, flags in supports.items() for k in range(3) if flags[k]}
    free = [d for d in range(3 * n) if d not in fixed]
    cols = _columns(xy, members, n)
    B = np.zeros((len(free), 3 * m))
    for c, col in enumerate(cols):
        for r, d in enumerate(free):
            B[r, c] = float(col.get(d, 0))
    p = np.array([float(P[d]) for d in free])
    # Unknowns: (a, ms, me) per member, t per member (|N| / axial), and the factor.
    nv = 4 * m + 1
    A_eq = np.zeros((len(free), nv))
    A_eq[:, :3 * m] = B
    A_eq[:, -1] = -p
    rows, rhs = [], []

    def row(bound, **coef):
        r = np.zeros(nv)
        for c, x in coef.items():
            r[int(c[1:])] += x
        rows.append(r)
        rhs.append(bound)

    for j, mb in enumerate(members):
        dx, dy, l2 = _geometry(xy, mb)
        ln = float(l2) ** 0.5
        na, mp, vs = float(mb.axial), float(mb.bending), float(mb.shear)
        a, s, e, t = (f"c{3 * j}", f"c{3 * j + 1}", f"c{3 * j + 2}", f"c{3 * m + j}")
        for sg in (1, -1):
            row(0, **{a: sg / (ln * na), t: -1})  # |a| / (L axial) <= t
            row(1, **{t: 1, s: sg / mp})  # t + |ms| / bending <= 1
            row(1, **{t: 1, e: sg / mp})  # t + |me| / bending <= 1
            row(vs * ln, **{s: sg, e: sg})  # |ms + me| / L <= shear
    cost = np.zeros(nv)
    cost[-1] = -1
    res = linprog(cost, A_ub=np.array(rows), b_ub=np.array(rhs), A_eq=A_eq,
                  b_eq=np.zeros(len(free)), bounds=[(None, None)] * nv, method="highs")
    if res.status != 0:
        raise ValueError(f"the linear program failed: {res.message}")
    mu_f = float(res.x[-1])
    if mu_f <= 0:
        raise ValueError("the frame carries no positive factor of the pattern")
    # Exact static state: lower the factor, round, and solve the node balances again exactly.
    _, _, piv = qr(B, pivoting=True)
    rank = np.linalg.matrix_rank(B)
    if rank < len(free):
        raise ValueError("the frame is a mechanism: some free direction has no stiffness")
    basis = sorted(piv[:rank])
    mu = Fraction(mu_f * (1 - float(margin))).limit_denominator(10**4)
    if mu > Fraction(mu_f) * (1 - margin):
        mu = Fraction(mu_f * (1 - 2 * float(margin))).limit_denominator(10**4)
    scale = float(mu) / mu_f
    q = [Fraction(round(res.x[c] * scale * 10**6), 10**6) for c in range(3 * m)]
    rhs_e = [mu * P[d] - sum(cols[c].get(d, 0) * q[c] for c in range(3 * m) if c not in basis)
             for d in free]
    sol = gauss_solve([[Fraction(cols[c].get(d, 0)) for c in basis] for d in free], rhs_e)
    for c, x in zip(basis, sol):
        q[c] = x
    forces, total = [], [Fraction(0)] * (3 * n)
    for j, mb in enumerate(members):
        dx, dy, l2 = _geometry(xy, mb)
        a, ms, me = q[3 * j:3 * j + 3]
        fx, fy = (a * dx - (ms + me) * dy) / l2, (a * dy + (ms + me) * dx) / l2
        forces.append((fx, fy, ms, me))
        for c in range(3):
            for d, w in cols[3 * j + c].items():
                total[d] += w * q[3 * j + c]
    reactions = [total[d] - mu * P[d] if d in fixed else Fraction(0) for d in range(3 * n)]
    if not mechanism:
        return mu, forces, reactions, None
    # Mechanism: the multipliers of the node balances, scaled so that the pattern does work 1.
    y = np.array(res.eqlin.marginals)
    v = np.zeros(3 * n)
    for r, d in enumerate(free):
        v[d] = y[r]
    work = float(np.dot(v, [float(x) for x in P]))
    if work == 0:
        raise ValueError("no mechanism found")
    v = v / work
    big = max(abs(v)) or 1.0
    motion = [Fraction(round(x / big * 10**9), 10**9) * Fraction(big).limit_denominator(10**6)
              for x in v]
    return mu, forces, reactions, motion


def frame_collapse_certificate(coords, members: Sequence[PlasticMember], loads: dict,
                               supports: dict, required, solution=None) -> dict:
    """A ``frame-collapse`` certificate: the frame carries ``required`` times the load
    pattern. ``solution`` is ``frame_collapse``'s result (computed if omitted)."""
    factor, forces, reactions, motion = solution or frame_collapse(coords, members, loads,
                                                                   supports)
    xy = [(Fraction(x), Fraction(y)) for x, y in coords]
    n = len(xy)
    P = [[Fraction(0)] * 3 for _ in range(n)]
    for i, row in loads.items():
        P[i] = [Fraction(x) for x in row]
    out = []
    for mb, (fx, fy, ms, me) in zip(members, forces):
        dx, dy, l2 = _geometry(xy, mb)
        data = {"fx": fx, "fy": fy, "ms": ms, "me": me, "axial": mb.axial, "shear": mb.shear,
                "bending": mb.bending, "bound": _root_up((fx * dx + fy * dy) ** 2 / l2)}
        out.append({"u": mb.u, "v": mb.v, **{k: _rat(Fraction(x)) for k, x in data.items()}})
    return {"kind": "frame-collapse", "coords": [[_rat(x), _rat(y)] for x, y in xy],
            "loads": [[_rat(x) for x in row] for row in P],
            "reactions": [[_rat(reactions[3 * i + k]) for k in range(3)] for i in range(n)],
            "supports": [{"node": i, "restrained": [bool(f) for f in flags]}
                         for i, flags in supports.items()],
            "members": out, "factor": _rat(factor), "required": _rat(Fraction(required)),
            "motion": [[_rat(motion[3 * i + k]) for k in range(3)] for i in range(n)]}


def _strength(mb):
    return {"u": mb.u, "v": mb.v, "axial": _rat(Fraction(mb.axial)),
            "shear": _rat(Fraction(mb.shear)), "bending": _rat(Fraction(mb.bending))}


def removal_scenario(coords, members: Sequence[PlasticMember], supports: dict, name: str,
                     removed: Sequence[int], loads: dict) -> dict:
    """One scenario of a ``frame-removal`` certificate: the frame without the members
    ``removed`` carries ``loads`` (the accidental combination). Its forces come from the
    collapse linear program of the damaged frame, scaled to factor 1; raises if the damaged
    frame carries less than the loads."""
    xy = [(Fraction(x), Fraction(y)) for x, y in coords]
    keep = [j for j in range(len(members)) if j not in set(removed)]
    used = sorted({members[j].u for j in keep} | {members[j].v for j in keep})
    for i, row in loads.items():
        if i not in used and any(Fraction(x) != 0 for x in row):
            raise ValueError(f"{name}: node {i} is loaded but no member is left at it")
    new = {i: k for k, i in enumerate(used)}
    sub = [PlasticMember(new[members[j].u], new[members[j].v], members[j].axial,
                         members[j].shear, members[j].bending) for j in keep]
    mu, forces, reactions, _ = frame_collapse(
        [coords[i] for i in used], sub, {new[i]: r for i, r in loads.items() if i in new},
        {new[i]: f for i, f in supports.items() if i in new}, mechanism=False)
    if mu < 1:
        raise ValueError(f"{name}: the frame carries only {float(mu):.3f} times the loads")
    zero = {k: _rat(0) for k in ("fx", "fy", "ms", "me", "bound")}
    out = [dict(zero) for _ in members]
    for j, mb, (fx, fy, ms, me) in zip(keep, sub, forces):
        fx, fy, ms, me = fx / mu, fy / mu, ms / mu, me / mu
        a, b = xy[members[j].u], xy[members[j].v]
        dx, dy = b[0] - a[0], b[1] - a[1]
        out[j] = {"fx": _rat(fx), "fy": _rat(fy), "ms": _rat(ms), "me": _rat(me),
                  "bound": _rat(_root_up((fx * dx + fy * dy) ** 2 / (dx * dx + dy * dy)))}
    react = [[Fraction(0)] * 3 for _ in coords]
    for i, k in new.items():
        react[i] = [reactions[3 * k + c] / mu for c in range(3)]
    P = [[Fraction(0)] * 3 for _ in coords]
    for i, row in loads.items():
        P[i] = [Fraction(x) for x in row]
    return {"name": name, "removed": list(removed),
            "loads": [[_rat(x) for x in row] for row in P],
            "reactions": [[_rat(x) for x in row] for row in react], "forces": out}


def frame_removal_certificate(coords, members: Sequence[PlasticMember], supports: dict,
                              scenarios) -> dict:
    """A ``frame-removal`` certificate. ``scenarios`` is a list of ``(name, removed members,
    loads)``; every scenario is solved by ``removal_scenario``."""
    return {"kind": "frame-removal", "coords": [[_rat(Fraction(x)), _rat(Fraction(y))]
                                                for x, y in coords],
            "supports": [{"node": i, "restrained": [bool(f) for f in flags]}
                         for i, flags in supports.items()],
            "members": [_strength(mb) for mb in members],
            "scenarios": [removal_scenario(coords, members, supports, n, r, ld)
                          for n, r, ld in scenarios]}


def frame_ductile_certificate(coords, members: Sequence[PlasticMember], overstrength,
                              joints=()) -> dict:
    """A ``frame-ductile`` certificate. ``joints`` is a list of ``(node, columns, beams,
    ratio)``. The checks are Lean's; the overstrength factor and the ratio come from a cited
    code."""
    return {"kind": "frame-ductile", "coords": [[_rat(Fraction(x)), _rat(Fraction(y))]
                                                for x, y in coords],
            "members": [_strength(mb) for mb in members],
            "overstrength": _rat(Fraction(overstrength)),
            "joints": [{"node": i, "columns": list(c), "beams": list(b),
                        "ratio": _rat(Fraction(r))} for i, c, b, r in joints]}
