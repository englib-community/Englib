"""Variety reduction: few part types for many uses, ``variety-reduction`` certificates.

Each use of a part (a joint, a bar position) needs a number of parts and has needs, one per
rule; a rule compares one property of a type with the need (``"atLeast"``, ``"atMost"`` or
``"equal"``). Each candidate type costs ``unit_cost`` per part and ``type_cost`` for being kept
at all (stocking, ordering, handling: the user's estimate).

Two ways to choose at most ``max_types`` types (NumPy and SciPy needed):

* ``"threshold"``: like the sequentially thresholded least squares of SINDy, solve the linear
  relaxation, drop the types it barely uses, and solve again until few enough remain;
* ``"exact"``: a mixed-integer program (HiGHS), for small problems.

Either way, ``variety_bound`` takes the dual of the linear relaxation and makes it exactly
valid with fractions: the checker proves that no choice of at most ``max_types`` types costs
less than the bound, whatever method chose the types.

Tolerances on extra cost (``tolerance=(per_use, total)``): against the lightest design (every
use with its cheapest allowed type), each use may cost at most ``per_use`` times the lightest
design's parts cost above its own cheapest type (so a rare use may take a clearly stronger
type), and all uses together at most ``total`` times it. The defaults ``PER_USE_TOLERANCE`` and
``TOTAL_TOLERANCE`` (1 % and 3 %) are a project choice, not a standard: set them for the work
at hand, or ``tolerance=None`` for none. The checker verifies both on the chosen assignment.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Sequence

from ._common import _rat

__all__ = ["PER_USE_TOLERANCE", "TOTAL_TOLERANCE", "PartType", "PartUse", "allowed_types",
           "lightest_types", "reduce_variety", "variety_bound", "variety_cost",
           "variety_reduction_certificate"]

#: Default largest extra cost of one use, as a share of the lightest design's parts cost (a
#: project choice, adjustable).
PER_USE_TOLERANCE = Fraction(1, 100)
#: Default largest extra cost of all uses together, as the same share (a project choice).
TOTAL_TOLERANCE = Fraction(3, 100)


@dataclass(frozen=True)
class PartType:
    """A candidate part type: its value of every property, its cost per part and its cost of
    being kept."""

    name: str
    values: tuple
    unit_cost: Fraction
    type_cost: Fraction


@dataclass(frozen=True)
class PartUse:
    """A use of parts: how many, and the need for every rule."""

    name: str
    quantity: Fraction
    need: tuple = field(default_factory=tuple)


def _holds(rel: str, value, need) -> bool:
    if rel == "atLeast":
        return value >= need
    if rel == "atMost":
        return value <= need
    if rel == "equal":
        return value == need
    raise ValueError(f"unknown relation {rel!r}")


def allowed_types(types: Sequence[PartType], uses: Sequence[PartUse], rules) -> list[list[int]]:
    """For every use, the indices of the types that meet all its rules. ``rules`` is a list of
    ``(property index, relation)``."""
    out = []
    for u in uses:
        ok = [t for t, ty in enumerate(types)
              if all(_holds(rel, Fraction(ty.values[p]), Fraction(u.need[k]))
                     for k, (p, rel) in enumerate(rules))]
        if not ok:
            raise ValueError(f"use {u.name!r}: no type meets its rules")
        out.append(ok)
    return out


def variety_cost(types, uses, chosen, assign) -> Fraction:
    """Exact cost of a choice: the parts, plus the cost of every type kept."""
    return (sum(Fraction(u.quantity) * Fraction(types[t].unit_cost) for u, t in zip(uses, assign))
            + sum(Fraction(types[t].type_cost) for t in set(chosen)))


def lightest_types(types, uses, allowed) -> list[int]:
    """The cheapest type per part that may serve each use (the lightest design)."""
    out = []
    for i, u in enumerate(uses):
        if not allowed[i]:
            raise ValueError(f"use {u.name!r}: no type may serve it")
        out.append(min(allowed[i], key=lambda t: Fraction(types[t].unit_cost)))
    return out


def _tolerated(types, uses, allowed, tolerance):
    """The types each use may take within the per-use tolerance, and the cap on the parts cost
    from the total one (``None`` without tolerances)."""
    if tolerance is None:
        return allowed, None, None
    per_use, total = (Fraction(x) for x in tolerance)
    light = lightest_types(types, uses, allowed)
    cost = lambda i, t: Fraction(uses[i].quantity) * Fraction(types[t].unit_cost)
    base = sum((cost(i, light[i]) for i in range(len(uses))), Fraction(0))
    ok = [[t for t in allowed[i] if cost(i, t) - cost(i, light[i]) <= per_use * base]
          for i in range(len(uses))]
    return ok, (1 + total) * base, light


def _cheapest(types, uses, allowed, keep):
    assign = []
    for i, u in enumerate(uses):
        cands = [t for t in allowed[i] if t in keep]
        if not cands:
            raise ValueError(f"use {u.name!r}: no kept type may serve it")
        assign.append(min(cands, key=lambda t: Fraction(types[t].unit_cost)))
    return assign


def _relaxation(types, uses, allowed, max_types, active, integer=False, cap=None):
    """Solve the linear relaxation (or the mixed-integer program) restricted to ``active``."""
    import numpy as np
    from scipy.optimize import LinearConstraint, milp
    from scipy.sparse import lil_matrix

    act = sorted(active)
    col = {t: k for k, t in enumerate(act)}
    pairs = [(i, t) for i in range(len(uses)) for t in allowed[i] if t in active]
    ny = len(act)
    nv = ny + len(pairs)
    cost = np.zeros(nv)
    for t in act:
        cost[col[t]] = float(types[t].type_cost)
    for k, (i, t) in enumerate(pairs):
        cost[ny + k] = float(uses[i].quantity) * float(types[t].unit_cost)
    A_eq = lil_matrix((len(uses), nv))
    A_link = lil_matrix((len(pairs), nv))
    for k, (i, t) in enumerate(pairs):
        A_eq[i, ny + k] = 1
        A_link[k, ny + k] = 1
        A_link[k, col[t]] = -1
    A_card = lil_matrix((1, nv))
    A_card[0, :ny] = 1
    cons = [LinearConstraint(A_eq.tocsr(), 1, 1), LinearConstraint(A_link.tocsr(), -np.inf, 0),
            LinearConstraint(A_card.tocsr(), -np.inf, max_types)]
    if cap is not None:  # the parts cost within the total tolerance
        A_cap = lil_matrix((1, nv))
        for k in range(len(pairs)):
            A_cap[0, ny + k] = cost[ny + k]
        cons.append(LinearConstraint(A_cap.tocsr(), -np.inf, float(cap)))
    integrality = np.zeros(nv)
    if integer:
        integrality[:ny] = 1
    res = milp(cost, constraints=cons, integrality=integrality,
               bounds=(np.zeros(nv), np.ones(nv)))
    if res.status != 0:
        raise ValueError(f"no choice of at most {max_types} types serves every use: "
                         f"{res.message}")
    return {t: res.x[col[t]] for t in act}


def reduce_variety(types: Sequence[PartType], uses: Sequence[PartUse], rules, max_types: int,
                   method: str = "threshold", threshold: float = 0.5,
                   tolerance=(PER_USE_TOLERANCE, TOTAL_TOLERANCE)):
    """Choose at most ``max_types`` types and assign every use to its cheapest kept type.
    Returns ``(chosen, assign)``. ``method`` is ``"threshold"`` (sparse relaxation, repeated)
    or ``"exact"`` (mixed-integer program); ``tolerance`` is ``(per_use, total)`` or ``None``
    (see the module docstring)."""
    allowed, cap, _ = _tolerated(types, uses, allowed_types(types, uses, rules), tolerance)
    if method == "exact":
        y = _relaxation(types, uses, allowed, max_types, set(range(len(types))), integer=True,
                        cap=cap)
        keep = {t for t, val in y.items() if val > 0.5}
    elif method == "threshold":
        keep = set(range(len(types)))
        while True:
            y = _relaxation(types, uses, allowed, max_types, keep, cap=cap)
            # a type that is some use's last option stays
            needed = {a[0] for a in ([t for t in al if t in keep] for al in allowed)
                      if len(a) == 1}
            drop = {t for t in keep if y[t] < threshold and t not in needed}
            if len(keep) - len(drop) < 1 or (not drop and len(keep) > max_types):
                drop = {min((t for t in keep if t not in needed), key=lambda t: y[t])}
            if not drop:
                break
            keep -= drop
            if len(keep) <= max_types and all(y[t] >= threshold for t in keep):
                break
    else:
        raise ValueError(f"unknown method {method!r}")
    assign = _cheapest(types, uses, allowed, keep)
    chosen = sorted(set(assign))
    if len(chosen) > max_types:
        raise ValueError(f"the {method} method kept {len(chosen)} types, above {max_types}")
    parts = sum((Fraction(u.quantity) * Fraction(types[t].unit_cost)
                 for u, t in zip(uses, assign)), Fraction(0))
    if cap is not None and parts > cap:
        raise ValueError(f"the {method} method went over the total tolerance (parts cost "
                         f"{float(parts):g} > {float(cap):g}); try method='exact'")
    return chosen, assign


def variety_bound(types: Sequence[PartType], uses: Sequence[PartUse], rules, max_types: int):
    """Prices ``(prices, type_price)`` that prove a lower bound of the cost of every choice of
    at most ``max_types`` types: the dual of the linear relaxation, rounded, then made exactly
    valid by raising ``type_price`` where needed."""
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix

    allowed = allowed_types(types, uses, rules)
    T, d = len(types), len(uses)
    pairs = [(i, t) for i in range(d) for t in allowed[i]]
    nv = T + len(pairs)
    cost = np.zeros(nv)
    cost[:T] = [float(t.type_cost) for t in types]
    for k, (i, t) in enumerate(pairs):
        cost[T + k] = float(uses[i].quantity) * float(types[t].unit_cost)
    A_eq = lil_matrix((d, nv))
    A_ub = lil_matrix((len(pairs) + 1, nv))
    for k, (i, t) in enumerate(pairs):
        A_eq[i, T + k] = 1
        A_ub[k, T + k] = 1
        A_ub[k, t] = -1
    A_ub[len(pairs), :T] = 1
    b_ub = np.zeros(len(pairs) + 1)
    b_ub[-1] = max_types
    res = linprog(cost, A_ub=A_ub.tocsr(), b_ub=b_ub, A_eq=A_eq.tocsr(), b_eq=np.ones(d),
                  bounds=(0, None), method="highs")
    if res.status != 0:
        raise ValueError(f"the linear relaxation failed: {res.message}")
    prices = [Fraction(float(x)).limit_denominator(10**6) for x in res.eqlin.marginals]
    lam = max(Fraction(0), Fraction(float(-res.ineqlin.marginals[-1])).limit_denominator(10**6))
    for t, ty in enumerate(types):  # make every type's constraint hold exactly
        got = sum(max(Fraction(0), prices[i] - Fraction(uses[i].quantity) * Fraction(ty.unit_cost))
                  for i in range(d) if t in allowed[i])
        lam = max(lam, got - Fraction(ty.type_cost))
    return prices, lam


def variety_reduction_certificate(properties: Sequence[str], types: Sequence[PartType],
                                  uses: Sequence[PartUse], rules, max_types: int,
                                  chosen=None, assign=None, bound=None,
                                  method: str = "threshold",
                                  tolerance=(PER_USE_TOLERANCE, TOTAL_TOLERANCE)) -> dict:
    """A ``variety-reduction`` certificate. ``chosen`` and ``assign`` come from
    ``reduce_variety`` and ``bound`` from ``variety_bound`` (computed if omitted); with
    ``tolerance``, the certificate also claims the tolerances on extra cost."""
    if chosen is None or assign is None:
        chosen, assign = reduce_variety(types, uses, rules, max_types, method,
                                        tolerance=tolerance)
    prices, lam = bound or variety_bound(types, uses, rules, max_types)
    q = lambda x: _rat(Fraction(x))
    return {"kind": "variety-reduction", "properties": list(properties),
            "types": [{"name": t.name, "values": [q(x) for x in t.values],
                       "unitCost": q(t.unit_cost), "typeCost": q(t.type_cost)} for t in types],
            "rules": [{"property": p, "relation": rel} for p, rel in rules],
            "uses": [{"name": u.name, "quantity": q(u.quantity), "need": [q(x) for x in u.need]}
                     for u in uses],
            "maxTypes": max_types, "chosen": list(chosen), "assign": list(assign),
            "prices": [q(x) for x in prices], "typePrice": q(lam),
            **({} if tolerance is None else {
                "lightest": lightest_types(types, uses, allowed_types(types, uses, rules)),
                "perUseTolerance": q(tolerance[0]), "totalTolerance": q(tolerance[1])})}
