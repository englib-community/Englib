"""Producers of the certificates of the civil field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Sequence

from ._common import (  # noqa: F401
    Buckling,
    Member,
    TrussProblem,
    Vec,
    _matmul,
    _rat,
    _root_up,
    _rref,
    _transpose,
    gauss_solve,
    inverse,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "ALLOWABLE_STRESS_V1",
    "FrameMember",
    "HEAD_LOSS_LAWS",
    "PipeNetwork",
    "_independent",
    "_solve_dense",
    "assembly_certificate",
    "assembly_sequence",
    "beam_certificate",
    "cable_certificate",
    "concrete_section_certificate",
    "design_certificate",
    "equilibrium_system",
    "footing_certificate",
    "frame_certificate",
    "joists_certificate",
    "left_null_vector",
    "lifts_certificate",
    "pipe_network_certificate",
    "retaining_wall_certificate",
    "rigid_modes",
    "solve_exact",
    "solve_pipe_network",
    "sorted_restrained_dofs",
    "stability_certificate",
    "statics_matrix",
    "storeys_certificate",
    "to_certificate",
]


def equilibrium_system(p: TrussProblem) -> tuple[list[list[Fraction]], list[Fraction]]:
    """Assemble ``A z = b`` with unknowns ``z = (q_0..q_{m-1}, reactions...)``.

    Row ``(i, k)`` is nodal equilibrium of node ``i`` in direction ``k``.
    """
    d, m = p.dim, len(p.elements)
    dofs = p.restrained_dofs()
    rows = p.n * d
    A = [[Fraction(0)] * (m + len(dofs)) for _ in range(rows)]
    b = [Fraction(0)] * rows
    for e, (u, v) in enumerate(p.elements):
        for k in range(d):
            A[u * d + k][e] += p.coords[v][k] - p.coords[u][k]
            A[v * d + k][e] += p.coords[u][k] - p.coords[v][k]
    for j, (i, k) in enumerate(dofs):
        A[i * d + k][m + j] = Fraction(1)
    for i in range(p.n):
        for k in range(d):
            b[i * d + k] = -p.loads[i][k]
    return A, b


def solve_exact(p: TrussProblem) -> tuple[list[Fraction], list[Vec]]:
    """Return force densities ``q`` and the reaction field ``r`` (per node)."""
    A, b = equilibrium_system(p)
    z = gauss_solve(A, b)
    m = len(p.elements)
    r = [[Fraction(0)] * p.dim for _ in range(p.n)]
    for j, (i, k) in enumerate(p.restrained_dofs()):
        r[i][k] = z[m + j]
    return z[:m], r


def to_certificate(p: TrussProblem, q: Iterable[Fraction], r: Sequence[Vec]) -> dict:
    """Encode a claimed solution in the Englib certificate format."""
    return {
        "dim": p.dim,
        "coords": [[_rat(x) for x in row] for row in p.coords],
        "elements": [{"u": u, "v": v, "q": _rat(qe)} for (u, v), qe in zip(p.elements, q)],
        "loads": [[_rat(x) for x in row] for row in p.loads],
        "supports": [{"node": i, "restrained": flags} for i, flags in p.supports],
        "reactions": [[_rat(x) for x in row] for row in r],
    }


#: Strength law known to the checker.
ALLOWABLE_STRESS_V1 = ("allowable-stress", 1)


def design_certificate(p: TrussProblem, members: Sequence[Member], buckling: Buckling,
                       q: Sequence[Fraction] | None = None, r: Sequence[Vec] | None = None,
                       strength_law: tuple[str, int] = ALLOWABLE_STRESS_V1) -> dict:
    """A ``truss-design`` certificate: the exact equilibrium state (solved
    here unless ``q``, ``r`` are given), member properties and the laws."""
    if q is None or r is None:
        q, r = solve_exact(p)
    cert = {"kind": "truss-design", **to_certificate(p, q, r)}
    cert["members"] = [{"area": _rat(m.area), "allowableStress": _rat(m.allowable_stress),
                        "yieldStress": _rat(m.yield_stress),
                        "youngModulus": _rat(m.young_modulus), "secondMoment": _rat(m.second_moment)}
                       for m in members]
    cert["strengthLaw"] = {"name": strength_law[0], "version": strength_law[1]}
    cert["bucklingLaw"] = {"name": buckling.law[0], "version": buckling.law[1]}
    cert["bucklingFactor"] = _rat(Fraction(buckling.factor))
    cert["effectiveLengthFactor"] = _rat(Fraction(buckling.length_factor))
    cert["piSqLower"] = _rat(Fraction(buckling.pi_sq))
    return cert


def sorted_restrained_dofs(p: TrussProblem) -> list[tuple[int, int]]:
    """Restrained ``(node, dof)`` pairs sorted by ``node * d + dof``.

    This is the row order of the reaction part of a right inverse."""
    return sorted(set(p.restrained_dofs()))


def statics_matrix(p: TrussProblem) -> list[list[Fraction]]:
    """``S = [A | E]``: rows ``node*d + dof``, columns elements then sorted restrained DOFs."""
    d, m = p.dim, len(p.elements)
    dofs = sorted_restrained_dofs(p)
    S = [[Fraction(0)] * (m + len(dofs)) for _ in range(p.n * d)]
    for e, (u, v) in enumerate(p.elements):
        for k in range(d):
            S[u * d + k][e] += p.coords[v][k] - p.coords[u][k]
            S[v * d + k][e] += p.coords[u][k] - p.coords[v][k]
    for j, (i, k) in enumerate(dofs):
        S[i * d + k][m + j] = Fraction(1)
    return S


def left_null_vector(S: Sequence[Sequence[Fraction]]) -> list[Fraction] | None:
    """A nonzero ``u`` with ``Sᵀ u = 0``, or ``None`` if ``S`` has full row rank."""
    St = _transpose(S)
    R, piv = _rref(St)
    nvars = len(S)
    free = [c for c in range(nvars) if c not in piv]
    if not free:
        return None
    f = free[0]
    u = [Fraction(0)] * nvars
    u[f] = Fraction(1)
    for row, c in enumerate(piv):
        u[c] = -R[row][f]
    # scale to integers for readability
    from math import lcm
    den = lcm(*(x.denominator for x in u))
    return [x * den for x in u]


def stability_certificate(p: TrussProblem) -> dict:
    """Exact rank analysis of ``S = [A | E]``.

    * full row rank  -> ``rightInverse`` ``G = Sᵀ (S Sᵀ)⁻¹`` (equal to ``S⁻¹`` when
      ``S`` is square, i.e. when the truss is statically determinate);
    * otherwise      -> ``mechanism``: a nonzero ``u`` with ``Sᵀ u = 0``.
    """
    S = statics_matrix(p)
    cert: dict = {
        "kind": "truss-stability",
        "dim": p.dim,
        "coords": [[_rat(x) for x in row] for row in p.coords],
        "elements": [{"u": u, "v": v} for u, v in p.elements],
        "supports": [{"node": i, "restrained": flags} for i, flags in p.supports],
    }
    u = left_null_vector(S)
    if u is None:
        St = _transpose(S)
        G = _matmul(St, inverse(_matmul(S, St)))
        cert["rightInverse"] = [[_rat(x) for x in row] for row in G]
    else:
        d = p.dim
        cert["mechanism"] = [[_rat(u[i * d + k]) for k in range(d)] for i in range(p.n)]
    return cert


def _independent(rows: list[list[Fraction]]) -> bool:
    return len(_rref(rows)[1]) == len(rows) if rows else True


def rigid_modes(p: TrussProblem) -> list[list[list[Fraction]]]:
    """The ``d(d+1)/2`` rigid motions, in the checker's order: translations
    ``e_0 .. e_{d-1}``, then for each pair ``k < l`` the rotation
    ``x_l e_k - x_k e_l``. Each is a displacement field (``n`` rows of ``d``)."""
    d = p.dim
    modes = []
    for a in range(d):
        modes.append([[Fraction(int(k == a)) for k in range(d)] for _ in range(p.n)])
    for k in range(d):
        for l in range(k + 1, d):
            mode = []
            for x in p.coords:
                v = [Fraction(0)] * d
                v[k], v[l] = Fraction(x[l]), -Fraction(x[k])
                mode.append(v)
            modes.append(mode)
    return modes


def assembly_sequence(p: TrussProblem, rigid_base: bool = False
                      ) -> tuple[list[dict], list[dict] | None] | None:
    """Greedy Henneberg-type assembly, or ``None``.

    Repeatedly places a node held by ``d`` independent constraints: members
    to nodes already placed, or *fixed* directions of the node. Each step
    lists the chosen constraints as ``{"element": j}`` or ``{"direction": k}``.

    * ``rigid_base=False`` (from the ground): fixed directions are the
      supports. Placing a node never prevents placing another, so the greedy
      search finds a sequence whenever one exists.
    * ``rigid_base=True``: fixed directions are chosen freely, up to
      ``d(d+1)/2`` of them (the *base*), as long as the rigid motions stay
      independent on them; the supports are checked separately. Returns
      ``(steps, base)``. This greedy choice is a heuristic.
    """
    d = p.dim
    restrained = set(p.restrained_dofs())
    D = d * (d + 1) // 2
    modes = rigid_modes(p) if rigid_base else []
    incident: list[list[int]] = [[] for _ in range(p.n)]
    for j, (a, b) in enumerate(p.elements):
        incident[a].append(j)
        incident[b].append(j)
    placed: set[int] = set()
    steps: list[dict] = []
    base: list[dict] = []
    base_rows: list[list[Fraction]] = []
    unit = lambda k: [Fraction(int(i == k)) for i in range(d)]

    def held_by(v: int) -> list[tuple[dict, list[Fraction]]]:
        cands: list[tuple[dict, list[Fraction]]] = []
        if not rigid_base:
            cands += [({"direction": k}, unit(k)) for k in range(d) if (v, k) in restrained]
        for j in incident[v]:
            a, b = p.elements[j]
            w = b if a == v else a
            if w in placed:
                cands.append(({"element": j},
                              [Fraction(p.coords[w][i]) - Fraction(p.coords[v][i]) for i in range(d)]))
        chosen: list[tuple[dict, list[Fraction]]] = []
        for c in cands:
            if len(chosen) < d and _independent([r for _, r in chosen] + [c[1]]):
                chosen.append(c)
        return chosen

    def place(v: int, chosen: list[tuple[dict, list[Fraction]]]) -> None:
        placed.add(v)
        steps.append({"node": v, "constraints": [c for c, _ in chosen]})
        for j in incident[v]:
            a, b = p.elements[j]
            work.append(b if a == v else a)

    work = deque(range(p.n))
    while len(placed) < p.n:
        while work:  # place every node held by d constraints
            v = work.popleft()
            if v not in placed and len(chosen := held_by(v)) == d:
                place(v, chosen)
        if len(placed) == p.n:
            break
        if not rigid_base:
            return None
        # rigid base: take the best-held node, complete it with base directions
        v, chosen = max(((v, held_by(v)) for v in range(p.n) if v not in placed),
                        key=lambda t: len(t[1]))
        for k in range(d):
            if len(chosen) == d:
                break
            row = [mode[v][k] for mode in modes]
            if (len(base) < D and _independent([r for _, r in chosen] + [unit(k)])
                    and _independent(base_rows + [row])):
                chosen.append(({"direction": k}, unit(k)))
                base.append({"node": v, "direction": k})
                base_rows.append(row)
        if len(chosen) < d:
            return None
        place(v, chosen)
    if rigid_base:
        if len(base) != D:
            return None
        # the supports must stop every rigid motion
        S = [[mode[i][k] for mode in modes] for i, k in restrained]
        if len(_rref(S)[1]) < D if S else D > 0:
            return None
        return steps, base
    return steps, None


def assembly_certificate(p: TrussProblem) -> dict | None:
    """A ``truss-stability`` certificate with an ``assembly`` sequence.

    Tries an assembly from the ground first, then one relative to a rigid
    base. Its size is linear in the truss (``d`` small integers per node),
    whereas a ``rightInverse`` has ``(m + r) · d n`` rationals. ``None`` when
    no sequence was found (a mechanism, or a stable truss that needs another
    certificate; use ``stability_certificate``)."""
    found = assembly_sequence(p) or assembly_sequence(p, rigid_base=True)
    if found is None:
        return None
    steps, base = found
    cert = {
        "kind": "truss-stability",
        "dim": p.dim,
        "coords": [[_rat(x) for x in row] for row in p.coords],
        "elements": [{"u": u, "v": v} for u, v in p.elements],
        "supports": [{"node": i, "restrained": flags} for i, flags in p.supports],
        "assembly": steps,
    }
    if base is not None:
        cert["base"] = base
    return cert


#: Head-loss laws Englib knows: name -> (version, exponent of |Q|), ``h = r Q |Q|^e``.
#: Flow exponents from the US EPA Draft EPANET 2.2 Users Manual (2019), Table 3.1.
HEAD_LOSS_LAWS = {"quadratic": (1, Fraction(1)), "hazen-williams": (1, Fraction(213, 250))}


@dataclass
class PipeNetwork:
    """Pipes ``(u, v, r)`` with head loss ``r Q |Q|^e`` (``law``: ``"quadratic"``, e = 1, or
    ``"hazen-williams"``, e = 0.852); reservoirs ``{node: head}``; demand per node. Coherent
    units, e.g. m, m³/s and the matching resistance.

    For the pressure, give ``elevations`` (one per node, from the same level as the heads) and a
    least pressure head, a largest one or both: one number, for every junction, or a list with one
    entry per node, ``None`` where there is no limit. The pressure head is head minus elevation."""

    n: int
    pipes: list[tuple[int, int, Fraction]]
    reservoirs: dict[int, Fraction]
    demands: list[Fraction]
    law: str = "quadratic"
    elevations: list[Fraction] | None = None
    min_pressure_head: Fraction | list[Fraction | None] | None = None
    max_pressure_head: Fraction | list[Fraction | None] | None = None


def _solve_dense(M: list[list[float]], b: list[float]) -> list[float]:
    n = len(M)
    A = [row[:] + [b[i]] for i, row in enumerate(M)]
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(A[r][c]))
        if abs(A[piv][c]) < 1e-300:
            raise ValueError("singular Jacobian")
        A[c], A[piv] = A[piv], A[c]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [A[i][n] / A[i][i] for i in range(n)]


def solve_pipe_network(net: PipeNetwork, iters: int = 100) -> tuple[list[float], list[float]]:
    """Floating-point steady state by Newton's method (untrusted): flows and heads."""
    ex = float(HEAD_LOSS_LAWS[net.law][1])
    m, junctions = len(net.pipes), [i for i in range(net.n) if i not in net.reservoirs]
    col = {i: m + k for k, i in enumerate(junctions)}
    Q = [0.01] * m
    H = [float(net.reservoirs.get(i, 0)) for i in range(net.n)]
    if junctions:
        h0 = max(float(h) for h in net.reservoirs.values())
        for i in junctions:
            H[i] = h0
    for _ in range(iters):
        F, J = [], []
        for e, (u, v, r) in enumerate(net.pipes):
            row = [0.0] * (m + len(junctions))
            row[e] = -(1 + ex) * float(r) * max(abs(Q[e]), 1e-9) ** ex
            if u in col:
                row[col[u]] += 1
            if v in col:
                row[col[v]] -= 1
            F.append(H[u] - H[v] - float(r) * Q[e] * abs(Q[e]) ** ex)
            J.append(row)
        for i in junctions:
            row = [0.0] * (m + len(junctions))
            out = float(net.demands[i])
            for e, (u, v, _) in enumerate(net.pipes):
                if u == i:
                    row[e] += 1; out += Q[e]
                if v == i:
                    row[e] -= 1; out -= Q[e]
            F.append(out)
            J.append(row)
        if max(abs(f) for f in F) < 1e-13:
            break
        dx = _solve_dense(J, [-f for f in F])
        Q = [q + d for q, d in zip(Q, dx[:m])]
        for i in junctions:
            H[i] += dx[col[i]]
    return Q, H


def pipe_network_certificate(net: PipeNetwork, max_den: int = 10**9) -> dict:
    """A ``pipe-network`` certificate: continuity exact, energy within a tolerance.

    Solves in floating point, then rationalises the flows of the pipes that
    close loops, computes all other flows **exactly** from continuity on a
    spanning forest rooted at the reservoirs, and propagates heads exactly
    along that forest. Only loop-closing pipes keep an energy residual; the
    tolerance is the largest residual (zero for branched networks with the quadratic law; with
    another law, the losses are rounded and a small margin is added).

    With ``elevations`` and limits on the pressure head in ``net``, the checker also proves that
    the exact steady state keeps them. A state that breaks a limit is written all the same: the
    checker refuses it and names the node and what is missing."""
    version, ex = HEAD_LOSS_LAWS[net.law]
    exact = ex == 1

    def loss_of(r: Fraction, q: Fraction) -> Fraction:
        if exact:
            return r * q * abs(q)
        return r * q * Fraction(round(float(abs(q)) ** float(ex) * 10**15), 10**15)

    Qf, _ = solve_pipe_network(net)
    m = len(net.pipes)
    incident: list[list[int]] = [[] for _ in range(net.n)]
    for e, (u, v, _) in enumerate(net.pipes):
        incident[u].append(e)
        incident[v].append(e)
    parent: dict[int, int | None] = {i: None for i in net.reservoirs}
    order = list(net.reservoirs)
    queue = deque(order)
    while queue:  # multi-source BFS: a forest with one reservoir per tree
        i = queue.popleft()
        for e in incident[i]:
            u, v, _ = net.pipes[e]
            w = v if u == i else u
            if w not in parent:
                parent[w] = e
                order.append(w)
                queue.append(w)
    if len(parent) < net.n:
        raise ValueError("some junction is not connected to a reservoir")
    tree = {e for e in parent.values() if e is not None}
    Q: list[Fraction | None] = [None] * m
    for e in range(m):
        if e not in tree:
            Q[e] = Fraction(Qf[e]).limit_denominator(max_den)
    for i in reversed(order):  # leaves first: solve continuity for the parent pipe
        e = parent[i]
        if e is None:
            continue
        out = Fraction(-net.demands[i])  # required net outflow at junction i
        for f in incident[i]:
            if f != e:
                u, v, _ = net.pipes[f]
                out -= Q[f] if u == i else -Q[f]
        u, v, _ = net.pipes[e]
        Q[e] = out if u == i else -out
    H: dict[int, Fraction] = dict(net.reservoirs)
    for i in order:  # parents first: exact heads along the forest
        e = parent[i]
        if e is None:
            continue
        u, v, r = net.pipes[e]
        loss = loss_of(r, Q[e])
        H[i] = H[u] - loss if v == i else H[v] + loss
        if not exact:  # keep the numbers short: the tolerance covers the rounding
            H[i] = Fraction(round(H[i] * 10**12), 10**12)
    residual = max((abs(H[u] - H[v] - loss_of(r, Q[e])) for e, (u, v, r) in enumerate(net.pipes)),
                   default=Fraction(0))
    if not exact:  # margin for the rounded powers
        residual += Fraction(1, 10**9) * max((abs(loss_of(r, Q[e])) for e, (_, _, r)
                                             in enumerate(net.pipes)), default=Fraction(1))
    tol = Fraction(-((-residual * 10**12) // 1), 10**12)  # round up to 1e-12
    out = {
        "kind": "pipe-network",
        "pipes": [{"u": u, "v": v, "resistance": _rat(r)} for u, v, r in net.pipes],
        "reservoirs": [{"node": i, "head": _rat(h)} for i, h in net.reservoirs.items()],
        "demands": [_rat(d) for d in net.demands],
        "flows": [_rat(q) for q in Q],
        "heads": [_rat(H[i]) for i in range(net.n)],
        "tolerance": _rat(tol),
    }
    if net.law != "quadratic":
        out["law"] = {"name": net.law, "version": version}
    limits = {"minPressureHead": net.min_pressure_head, "maxPressureHead": net.max_pressure_head}
    if net.elevations is not None:
        out["elevations"] = [_rat(Fraction(z)) for z in net.elevations]
    elif any(x is not None for x in limits.values()):
        raise ValueError("limits on the pressure need the elevations of the nodes")
    for name, limit in limits.items():
        if isinstance(limit, (list, tuple)):
            out[name] = [None if x is None else _rat(Fraction(x)) for x in limit]
        elif limit is not None:
            out[name] = _rat(Fraction(limit))
    return out


def beam_certificate(support, *, span, modulus, inertia, fibre, stress, deflection,
                     uniform=0, point=0) -> dict:
    """A ``beam`` certificate, in consistent units. ``support`` is ``"simple"`` (two
    supports, ``point`` at mid span) or ``"cantilever"`` (``point`` at the free end).
    ``fibre`` is the distance from the axis to the farthest fibre; ``stress`` and
    ``deflection`` are limits."""
    data = {"span": span, "uniform": uniform, "point": point, "modulus": modulus,
            "inertia": inertia, "fibre": fibre, "stress": stress, "deflection": deflection}
    return {"kind": "beam", "support": support,
            **{k: _rat(Fraction(x)) for k, x in data.items()}}


@dataclass(frozen=True)
class FrameMember:
    """A straight member from node ``u`` to node ``v``: stiffnesses ``ea`` and ``ei``, and
    strengths in axial force, shear and bending."""

    u: int
    v: int
    ea: Fraction
    ei: Fraction
    axial: Fraction
    shear: Fraction
    bending: Fraction


def frame_certificate(coords, members: Sequence[FrameMember], loads: dict, supports: dict) -> dict:
    """A ``frame`` certificate. ``loads`` maps a node to ``(horizontal, vertical,
    anticlockwise moment)`` and ``supports`` maps a node to three flags (horizontal,
    vertical, rotation). The elastic state is computed with lengths rounded to fractions;
    equilibrium is exact whatever the rounding. Strength is checked by Lean, not here."""
    xy = [(Fraction(x), Fraction(y)) for x, y in coords]
    ndof = 3 * len(xy)
    P = [Fraction(0)] * ndof
    for i, row in loads.items():
        for k, x in enumerate(row):
            P[3 * i + k] = Fraction(x)
    fixed = {3 * i + k for i, flags in supports.items() for k in range(3) if flags[k]}
    free = [d for d in range(ndof) if d not in fixed]
    K = [[Fraction(0)] * ndof for _ in range(ndof)]
    parts = []
    for mb in members:
        dx, dy = xy[mb.v][0] - xy[mb.u][0], xy[mb.v][1] - xy[mb.u][1]
        l2 = dx * dx + dy * dy
        if l2 == 0:
            raise ValueError(f"member {mb.u}-{mb.v} has no length")
        ln = _root_up(l2)
        # Forces at the two ends, from a = fx dx + fy dy and the two end moments.
        fx, fy = [dx / l2, -dy / l2, -dy / l2], [dy / l2, dx / l2, dx / l2]
        B = [fx, fy, [0, 1, 0], [-t for t in fx], [-t for t in fy], [0, 0, 1]]
        ea, ei = Fraction(mb.ea), Fraction(mb.ei)
        k = [[ea * ln, 0, 0], [0, 4 * ei / ln, 2 * ei / ln], [0, 2 * ei / ln, 4 * ei / ln]]
        kb = [[sum(k[a][c] * B[r][c] for c in range(3)) for r in range(6)] for a in range(3)]
        dofs = [3 * mb.u, 3 * mb.u + 1, 3 * mb.u + 2, 3 * mb.v, 3 * mb.v + 1, 3 * mb.v + 2]
        for r in range(6):
            for c in range(6):
                K[dofs[r]][dofs[c]] += sum(B[r][a] * kb[a][c] for a in range(3))
        parts.append((B, kb, dofs, l2))
    sol = gauss_solve([[K[r][c] for c in free] for r in free], [P[r] for r in free])
    U = [Fraction(0)] * ndof
    for d, x in zip(free, sol):
        U[d] = x
    total = [Fraction(0)] * ndof
    out = []
    for mb, (B, kb, dofs, l2) in zip(members, parts):
        q = [sum(kb[a][c] * U[dofs[c]] for c in range(6)) for a in range(3)]
        end = [sum(B[r][a] * q[a] for a in range(3)) for r in range(6)]
        for d, x in zip(dofs, end):
            total[d] += x
        data = {"fx": end[0], "fy": end[1], "ms": end[2], "me": end[5], "axial": mb.axial,
                "shear": mb.shear, "bending": mb.bending, "bound": _root_up(q[0] ** 2 / l2)}
        out.append({"u": mb.u, "v": mb.v, **{n: _rat(Fraction(x)) for n, x in data.items()}})
    rows = lambda v: [[_rat(v[3 * i + k]) for k in range(3)] for i in range(len(xy))]
    react = [total[d] - P[d] if d in fixed else Fraction(0) for d in range(ndof)]
    return {"kind": "frame", "coords": [[_rat(x), _rat(y)] for x, y in xy], "loads": rows(P),
            "reactions": rows(react),
            "supports": [{"node": i, "restrained": [bool(f) for f in flags]}
                         for i, flags in supports.items()],
            "members": out}


def joists_certificate(*, load, span, modulus, inertia, ratio) -> dict:
    """A ``joists`` certificate (N/m, m, Pa, m⁴, ratio)."""
    return {"kind": "joists", "load": [_rat(Fraction(x)) for x in load], "span": [_rat(Fraction(x)) for x in span], "modulus": [_rat(Fraction(x)) for x in modulus], "inertia": [_rat(Fraction(x)) for x in inertia], "ratio": [_rat(Fraction(x)) for x in ratio]}


def retaining_wall_certificate(*, k, soil, height, weight, arm, friction, factor) -> dict:
    """A ``retaining-wall`` certificate (-, kN/m³, m, kN, m, -, -)."""
    return {"kind": "retaining-wall", "k": _rat(Fraction(k)), "soil": _rat(Fraction(soil)), "height": _rat(Fraction(height)), "weight": _rat(Fraction(weight)), "arm": _rat(Fraction(arm)), "friction": _rat(Fraction(friction)), "factor": _rat(Fraction(factor))}


def lifts_certificate(cranes, lifts, *, radius_unit="m", load_unit="t", share=None) -> dict:
    """A ``lifts`` certificate. ``cranes``: a dict from name to a list of (radius, capacity)
    rows by increasing radius. ``lifts``: dicts with ``name``, ``crane``, ``radius`` and
    ``load`` (with hook block and rigging)."""
    c = {"kind": "lifts", "radiusUnit": radius_unit, "loadUnit": load_unit,
         "cranes": [{"name": n, "chart": [{"radius": _rat(Fraction(r)),
                                           "capacity": _rat(Fraction(w))} for r, w in rows]}
                    for n, rows in cranes.items()],
         "lifts": [{"name": l["name"], "crane": l["crane"], "radius": _rat(Fraction(l["radius"])),
                    "load": _rat(Fraction(l["load"]))} for l in lifts]}
    if share is not None:
        c["share"] = _rat(Fraction(share))
    return c


def cable_certificate(*, span, load, pull, strength, sag) -> dict:
    """A ``cable`` certificate, in consistent units."""
    data = {"span": span, "load": load, "pull": pull, "strength": strength, "sag": sag}
    return {"kind": "cable", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def storeys_certificate(floors) -> dict:
    """A ``storeys`` certificate. ``floors`` is a list of ``(force, stiffness, strength, drift)``,
    lowest first. The forces are given: no seismic standard is checked."""
    names = ("force", "stiffness", "strength", "drift")
    return {"kind": "storeys", **{name: [_rat(Fraction(f[i])) for f in floors]
                                  for i, name in enumerate(names)}}


def concrete_section_certificate(*, width, depth, steel, yield_stress, modulus, stress, ratio,
                                 strain, moment) -> dict:
    """A ``concrete-section`` certificate, in consistent units. No standard is checked."""
    data = {"width": width, "depth": depth, "steel": steel, "yield": yield_stress,
            "modulus": modulus, "stress": stress, "ratio": ratio, "strain": strain,
            "moment": moment}
    return {"kind": "concrete-section", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def footing_certificate(layers, *, width, length, load, moment, pressure, settlement) -> dict:
    """A ``footing`` certificate. ``layers`` is a list of ``(thickness, stiffness)``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "footing", "width": q(width), "length": q(length), "load": q(load),
            "moment": q(moment), "pressure": q(pressure),
            "layers": [{"thickness": q(t), "stiffness": q(e)} for t, e in layers],
            "settlement": q(settlement)}
