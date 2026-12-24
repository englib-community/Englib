"""Producers for ``frame-capacity-design``: capacity design of plane frames, demands proved from
equilibrium.

For each protected part, the producer finds its demand as an expression in the fuses (hinge
moments, load factors) and a free body (multipliers of the frame's equilibrium equations) that
proves it: an exact linear solve over the coefficients of every quantity of the frame. When no
solution exists, the demand is not fixed by the fuses and the loads (the frame stays statically
indeterminate after the hinges): ``ValueError``. Plain Python, exact fractions; the dense solve
suits frames of a few hundred members.
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence

from ._common import _rat

__all__ = ["axial_bound", "frame_capacity_design", "frame_capacity_certificate"]

_FORCES = {"fx": 0, "fy": 1, "ms": 2, "me": 3}


def _ids(n: int, m: int, pats: Sequence[str]):
    """Numbering of the quantities, as in the checker (``Frame.val``)."""
    def member(j, r):
        return 1 + 4 * j + r

    def node(i, k):
        return 1 + 4 * m + 3 * i + k

    def lam(v):
        return 1 + 4 * m + 3 * n + v
    return member, node, lam, 1 + 4 * m + 3 * n + len(pats)


def _geometry(coords, members, j):
    """``dx``, ``dy`` and the squared length of member ``j``."""
    u, v = members[j]
    dx = Fraction(coords[v][0]) - Fraction(coords[u][0])
    dy = Fraction(coords[v][1]) - Fraction(coords[u][1])
    return dx, dy, dx * dx + dy * dy


def _span_totals(coords, members, spans, j):
    """The total span load of member ``j`` (``loadX``, ``loadY``) and ``w L² / 2``."""
    w, a = spans.get(j, (Fraction(0), Fraction(0)))
    dx, dy, l2 = _geometry(coords, members, j)
    return -w * dy + a * dx, w * dx + a * dy, w * l2 / 2


def axial_bound(l2: Fraction) -> Fraction:
    """The checker's upper bound ``ℓ`` of a length whose square is ``l2`` (``axialBound``)."""
    l2 = Fraction(l2)
    return Fraction(math.isqrt(l2.numerator * l2.denominator * 10 ** 12) + 1,
                    10 ** 6 * l2.denominator)


def _at_form(coords, members, spans, j, r, t, member):
    """The forces at the section ``t`` of member ``j`` as a form (``Frame.atT``)."""
    t = Fraction(t)
    dx, dy, _ = _geometry(coords, members, j)
    lx, ly, c = _span_totals(coords, members, spans, j)
    c = t * t * c
    if r == 0:
        return {member(j, 0): Fraction(1), 0: t * lx}
    if r == 1:
        return {member(j, 1): Fraction(1), 0: t * ly}
    sign = 1 if r == 2 else -1
    return {member(j, 2): Fraction(sign), member(j, 1): -sign * t * dx,
            member(j, 0): sign * t * dy, 0: -sign * c}


def _equations(coords, members, restrained, loads, patterns, spans=None, pinned=()):
    """Every equation of the frame as a sparse form ``{quantity: coefficient}``: the moment
    balance of each member, then the three balances of each node (with the loads where there
    is no support), then ``ms = 0`` and ``me = 0`` of each pinned member. Returns the list and
    the index of the first node equation."""
    spans = spans or {}
    n, m = len(coords), len(members)
    names = list(patterns)
    member, node, lam, _ = _ids(n, m, names)
    eqs = []
    for j in range(m):
        dx, dy, _ = _geometry(coords, members, j)
        c = _span_totals(coords, members, spans, j)[2]
        eqs.append({member(j, 2): Fraction(1), member(j, 3): Fraction(1),
                    member(j, 1): -dx, member(j, 0): dy, 0: -c})
    at = [[] for _ in range(n)]
    for j, (u, v) in enumerate(members):
        at[u].append(j)
        if v != u:
            at[v].append(j)
    for i in range(n):
        for k in range(3):
            e: dict = {}

            def add(q, c):
                e[q] = e.get(q, Fraction(0)) + c
            for j in at[i]:
                u, v = members[j]
                if u == i:
                    add(member(j, k), Fraction(1))
                if v == i:
                    add(member(j, 3 if k == 2 else k), Fraction(1 if k == 2 else -1))
                    if k < 2:
                        add(0, -_span_totals(coords, members, spans, j)[k])
            add(node(i, k), Fraction(-1))
            if not restrained[i][k]:
                add(node(i, k), Fraction(1))
                add(0, -Fraction(loads[i][k]))
                for vi, name in enumerate(names):
                    add(lam(vi), -Fraction(patterns[name][i][k]))
            eqs.append(e)
    for j in pinned:
        eqs.append({member(j, 2): Fraction(1)})
        eqs.append({member(j, 3): Fraction(1)})
    return eqs, m


def _solve(A: list[list[Fraction]], b: list[Fraction]):
    """One solution of ``A x = b`` (free unknowns 0), or None."""
    rows, cols = len(A), len(A[0]) if A else 0
    M = [list(A[r]) + [b[r]] for r in range(rows)]
    piv, r = [], 0
    for c in range(cols):
        p = next((i for i in range(r, rows) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == rows:
            break
    if any(all(x == 0 for x in M[i][:cols]) and M[i][cols] != 0 for i in range(rows)):
        return None
    x = [Fraction(0)] * cols
    for i, c in enumerate(piv):
        x[c] = M[i][cols]
    return x


def frame_capacity_design(coords, members, supports, loads, fuses, parts, patterns=None,
                          span_loads=None, pinned=()):
    """For each protected part: its expression in the fuses (``fuses``: pairs (name, factor),
    in the order of the fuses), the constant ``other``, and the free body (``members``: pairs
    (member, multiplier); ``nodes``: (node, [wx, wy, wm]); ``pins``: (member, [ws, we])).

    ``span_loads``: triples (member, w, axial) of uniform loads per unit length, across the
    member (towards the left of the way from its start to its end) and along it; ``pinned``:
    the members pinned at both ends (no end moments). A fuse may be a member's axial force
    (``end`` = ``"axial"``, tension positive); a quantity of a demand may be
    ``("member", j, force, t)``, the forces at the section at the fraction ``t`` of the length
    (``fx``, ``fy``, ``ms`` on the part from the section to the end, ``me`` on the part from the
    start to the section).

    ``coords``: node coordinates; ``members``: pairs (start node, end node); ``supports``:
    pairs (node, [restrained x, y, rotation]); ``loads``: fixed load at each node (x, y,
    moment); ``patterns``: dict name -> loads at each node for a factor of 1; ``fuses``: dicts
    with ``name`` and either ``member`` and ``end`` (``"start"``/``"end"``) or ``pattern``;
    ``parts``: dicts with ``name`` and ``demand``, pairs (quantity, factor), a quantity being
    ``("member", j, "fx"|"fy"|"ms"|"me")``, ``("node", i, dof)`` or ``("pattern", name)``."""
    patterns = dict(patterns or {})
    names = list(patterns)
    n, m = len(coords), len(members)
    restrained = [[False] * 3 for _ in range(n)]
    for i, flags in supports:
        for k in range(3):
            restrained[i][k] = restrained[i][k] or bool(flags[k])
    member, node, lam, nq = _ids(n, m, names)
    spans: dict = {}
    for j, w, a in span_loads or ():
        w0, a0 = spans.get(j, (Fraction(0), Fraction(0)))
        spans[j] = (w0 + Fraction(w), a0 + Fraction(a or 0))
    pinned = sorted(set(pinned))
    eqs, _ = _equations(coords, members, restrained, loads, patterns, spans, pinned)
    fuse_q = []
    for u in fuses:
        if "pattern" in u:
            fuse_q.append({lam(names.index(u["pattern"])): Fraction(1)})
        elif u["end"] == "axial":
            dx, dy, l2 = _geometry(coords, members, u["member"])
            ell = axial_bound(l2)
            fuse_q.append({member(u["member"], 0): -dx / ell, member(u["member"], 1): -dy / ell})
        else:
            fuse_q.append({member(u["member"], 2 if u["end"] == "start" else 3): Fraction(1)})
    ne, nf = len(eqs), len(fuses)
    # unknowns: multipliers of the equations, fuse factors, constant
    A = [[Fraction(0)] * (ne + nf + 1) for _ in range(nq)]
    for e, form in enumerate(eqs):
        for q, c in form.items():
            A[q][e] += c
    for k, form in enumerate(fuse_q):
        for q, c in form.items():
            A[q][ne + k] += c
    A[0][ne + nf] += 1
    out = []
    for p in parts:
        b = [Fraction(0)] * nq
        for qty, factor in p["demand"]:
            if qty[0] == "member" and len(qty) > 3:
                form = _at_form(coords, members, spans, qty[1], _FORCES[qty[2]], qty[3], member)
            elif qty[0] == "member":
                form = {member(qty[1], _FORCES[qty[2]]): Fraction(1)}
            elif qty[0] == "node":
                form = {node(qty[1], qty[2]): Fraction(1)}
            else:
                form = {lam(names.index(qty[1])): Fraction(1)}
            for q, c in form.items():
                b[q] += Fraction(factor) * c
        x = _solve(A, b)
        if x is None:
            raise ValueError(f"{p['name']}: the demand is not fixed by the fuses and the loads")
        mw = [(j, x[j]) for j in range(m) if x[j] != 0]
        nw = []
        for i in range(n):
            w = [x[m + 3 * i + k] for k in range(3)]
            if any(w):
                nw.append((i, w))
        base = m + 3 * n
        pw = [(j, [x[base + 2 * t], x[base + 2 * t + 1]]) for t, j in enumerate(pinned)
              if x[base + 2 * t] != 0 or x[base + 2 * t + 1] != 0]
        terms = [(fuses[k]["name"], x[ne + k]) for k in range(nf) if x[ne + k] != 0]
        out.append({"name": p["name"], "fuses": terms, "other": x[ne + nf],
                    "members": mw, "nodes": nw, "pins": pw})
    return out


def frame_capacity_certificate(coords, members, supports, loads, fuses, parts, overstrength,
                               patterns=None, span_loads=None, pinned=()) -> dict:
    """A ``frame-capacity-design`` certificate: ``parts`` as for ``frame_capacity_design``,
    each also with ``strength`` and optionally ``reverse`` and ``oneSided``; ``fuses`` each
    also with ``strength`` and optionally ``reverse`` and ``overstrength``."""
    patterns = dict(patterns or {})
    found = frame_capacity_design(coords, members, supports, loads, fuses, parts, patterns,
                                  span_loads, pinned)
    r = lambda x: _rat(Fraction(x))  # noqa: E731

    def qty(q, factor):
        if q[0] == "member" and len(q) > 3:
            return {"member": q[1], "force": q[2], "at": r(q[3]), "factor": r(factor)}
        if q[0] == "member":
            return {"member": q[1], "force": q[2], "factor": r(factor)}
        if q[0] == "node":
            return {"node": q[1], "dof": q[2], "factor": r(factor)}
        return {"pattern": q[1], "factor": r(factor)}

    def fuse(u):
        o = {"name": u["name"], "strength": r(u["strength"])}
        if "pattern" in u:
            o["pattern"] = u["pattern"]
        else:
            o["member"], o["end"] = u["member"], u["end"]
        for key in ("reverse", "overstrength"):
            if key in u:
                o[key] = r(u[key])
        return o

    out_parts = []
    for p, s in zip(parts, found):
        o = {"name": p["name"], "demand": [qty(q, f) for q, f in p["demand"]],
             "fuses": [{"fuse": nm, "factor": r(a)} for nm, a in s["fuses"]],
             "other": r(s["other"]), "strength": r(p["strength"]),
             "freeBody": {"members": [{"member": j, "weight": r(w)} for j, w in s["members"]],
                          "nodes": [{"node": i, "weights": [r(x) for x in w]}
                                    for i, w in s["nodes"]]}}
        if "reverse" in p:
            o["reverse"] = r(p["reverse"])
        if p.get("oneSided"):
            o["oneSided"] = True
        if s["pins"]:
            o["freeBody"]["pins"] = [{"member": j, "weights": [r(x) for x in w]}
                                     for j, w in s["pins"]]
        out_parts.append(o)
    cert = {"kind": "frame-capacity-design",
            "coords": [[r(x), r(y)] for x, y in coords],
            "members": [dict({"u": u, "v": v}, **({"pinned": True} if j in set(pinned) else {}))
                        for j, (u, v) in enumerate(members)],
            "supports": [{"node": i, "restrained": [bool(f) for f in flags]}
                         for i, flags in supports],
            "loads": [[r(x) for x in row] for row in loads],
            "overstrength": r(overstrength),
            "fuses": [fuse(u) for u in fuses], "parts": out_parts}
    if span_loads:
        cert["spanLoads"] = [dict({"member": j, "w": r(w)}, **({"axial": r(a)} if a else {}))
                             for j, w, a in span_loads]
    if patterns:
        cert["patterns"] = [{"name": nm, "loads": [[r(x) for x in row] for row in pl]}
                            for nm, pl in patterns.items()]
    return cert
