"""Producers for ``capacity-design``: protected parts stronger than what the fuses can deliver.

Each protected part's demand is linear in the fuse forces; with every fuse anywhere within its
overstrength, the extreme demands come from each term at one end of its fuse's range. Exact
fractions; plain Python, linear in the number of terms.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from ._common import _rat

__all__ = ["capacity_design", "capacity_design_certificate", "constrained_bounds",
           "constraint_multipliers", "interaction_parts"]


def _range(fuse: dict, overstrength) -> tuple[Fraction, Fraction]:
    """The forces a fuse may carry: ``-over · reverse`` to ``over · strength``."""
    over = Fraction(fuse.get("overstrength", overstrength))
    hi = Fraction(fuse["strength"])
    lo = -Fraction(fuse.get("reverse", hi))
    return over * lo, over * hi


def capacity_design(fuses: Sequence[dict], parts: Sequence[dict], overstrength) -> list[dict]:
    """For each protected part: its smallest and largest demand with the fuses within their
    overstrength, and whether it holds (``lower ≥ -reverse`` and ``upper ≤ strength``).

    ``fuses``: dicts with ``name``, ``strength``, and optionally ``reverse`` (the strength the
    other way, as a magnitude; default ``strength``) and ``overstrength`` (default the given
    one). ``parts``: dicts with ``name``, ``demand`` (pairs ``(fuse name, factor)``), and
    optionally ``other`` (demand from other actions, default 0), ``reverse`` and ``oneSided``
    (no limit the other way); and ``strength``."""
    rng = {u["name"]: _range(u, overstrength) for u in fuses}
    out = []
    for p in parts:
        other = Fraction(p.get("other", 0))
        up = low = other
        for name, a in p["demand"]:
            a = Fraction(a)
            bot, top = rng[name]
            up += a * (top if a >= 0 else bot)
            low += a * (bot if a >= 0 else top)
        hi = Fraction(p["strength"])
        lo = None if p.get("oneSided") else -Fraction(p.get("reverse", hi))
        out.append({"name": p["name"], "lower": low, "upper": up,
                    "holds": (lo is None or lo <= low) and up <= hi})
    return out


def _residual(demand, constraints, ys):
    """The terms of ``demand`` minus ``y`` times those of each constraint ``(name, y)``, merged
    by fuse (as the checker's ``residual``)."""
    by_name = {c["name"]: c for c in constraints}
    out: dict = {}
    for n, a in demand:
        out[n] = out.get(n, Fraction(0)) + Fraction(a)
    for cname, y in ys:
        for n, a in by_name[cname]["terms"]:
            out[n] = out.get(n, Fraction(0)) - Fraction(y) * Fraction(a)
    return out


def constrained_bounds(fuses: Sequence[dict], part: dict, constraints: Sequence[dict],
                       overstrength, upper=(), lower=()):
    """The bounds the checker computes for ``part`` from the multipliers ``upper`` and
    ``lower`` (pairs ``(constraint name, y)``): ``(largest, smallest)`` demand over the fuse
    forces within the overstrength that satisfy the constraints, ``None`` for a side whose
    multipliers need a limit their constraint does not have. Exact; any multipliers give valid
    bounds, those of an optimal dual solution the best ones."""
    rng = {u["name"]: _range(u, overstrength) for u in fuses}
    by_name = {c["name"]: c for c in constraints}
    other = Fraction(part.get("other", 0))

    def side(ys, up):
        total = other
        for cname, y in ys:
            y = Fraction(y)
            c = by_name[cname]
            if y == 0:
                continue
            key = ("upper" if y > 0 else "lower") if up else ("lower" if y > 0 else "upper")
            if c.get(key) is None:
                return None
            total += y * Fraction(c[key])
        for n, a in _residual(part["demand"], constraints, ys).items():
            bot, top = rng[n]
            total += a * ((top if a >= 0 else bot) if up else (bot if a >= 0 else top))
        return total

    return side(upper, True), side(lower, False)


#: The largest denominator tried when rounding a floating-point multiplier to a fraction.
MULTIPLIER_DENOMINATOR = 10 ** 6


def constraint_multipliers(fuses: Sequence[dict], parts: Sequence[dict],
                           constraints: Sequence[dict], overstrength) -> list[dict]:
    """For each part, multipliers of the constraints that bound its demand from above and from
    below: ``{"upper": [(name, y)], "lower": [(name, y)]}``, from the dual solution of the
    linear programs of its largest and smallest demand over the fuse forces within the
    overstrength that satisfy the constraints (``lower <= sum factor * force <= upper``).

    Needs SciPy (``scipy.optimize.linprog``, HiGHS). The duals are floats: each is rounded to a
    fraction (denominator at most ``MULTIPLIER_DENOMINATOR``) when that gives a bound as good
    as the exact value of the float, otherwise the float's exact value is kept. The checker
    trusts none of this: it recomputes the bounds from the multipliers."""
    from scipy.optimize import linprog  # optional dependency

    names = [u["name"] for u in fuses]
    col = {n: k for k, n in enumerate(names)}
    rng = [_range(u, overstrength) for u in fuses]
    bounds = [(float(lo), float(hi)) for lo, hi in rng]
    eq, ub = [], []  # (constraint index, row, rhs, sign)
    for j, c in enumerate(constraints):
        row = [0.0] * len(names)
        for n, a in c["terms"]:
            row[col[n]] += float(Fraction(a))
        lo, hi = c.get("lower"), c.get("upper")
        if lo is not None and hi is not None and Fraction(lo) == Fraction(hi):
            eq.append((j, row, float(Fraction(hi))))
            continue
        if hi is not None:
            ub.append((j, row, float(Fraction(hi)), 1))
        if lo is not None:
            ub.append((j, [-v for v in row], -float(Fraction(lo)), -1))

    def duals(cost):
        res = linprog(cost, A_ub=[r[1] for r in ub] or None, b_ub=[r[2] for r in ub] or None,
                      A_eq=[r[1] for r in eq] or None, b_eq=[r[2] for r in eq] or None,
                      bounds=bounds, method="highs")
        if res.status != 0:
            raise ValueError(f"the linear program failed: {res.message}")
        y = [0.0] * len(constraints)
        for (j, _, _, sign), m in zip(ub, res.ineqlin.marginals if ub else []):
            y[j] += sign * m
        for (j, _, _), m in zip(eq, res.eqlin.marginals if eq else []):
            y[j] += m
        return y

    def exact(ys, p, up):
        rounded = [Fraction(v).limit_denominator(MULTIPLIER_DENOMINATOR) for v in ys]
        raw = [Fraction(v) for v in ys]
        best = None
        for cand in (rounded, raw):
            pairs = [(constraints[j]["name"], y) for j, y in enumerate(cand) if y != 0]
            b = constrained_bounds(fuses, p, constraints, overstrength,
                                   **({"upper": pairs} if up else {"lower": pairs}))[0 if up
                                                                                     else 1]
            if b is not None and (best is None or (b < best[0] if up else b > best[0])):
                best = (b, pairs)
        return best[1] if best else []

    out = []
    for p in parts:
        c = [0.0] * len(names)
        for n, a in p["demand"]:
            c[col[n]] += float(Fraction(a))
        up = exact([-v for v in duals([-v for v in c])], p, True)
        down = exact(duals(c), p, False)
        out.append({"upper": up, "lower": down})
    return out


def capacity_design_certificate(fuses: Sequence[dict], parts: Sequence[dict],
                                overstrength, *, amplified: Sequence[dict] | None = None,
                                states: Sequence[dict] | None = None,
                                constraints: Sequence[dict] | None = None,
                                columns: bool = False) -> dict:
    """A ``capacity-design`` certificate for the fuses and parts (as for ``capacity_design``).

    ``amplified``: groups ``{"name", "factor" k, "overstrength" (bool, optional), "omegaMin",
    "cap" (optional), "fuses": [{"fuse", "force" F, "offset" F0 (optional)}], "parts":
    [{"part", "base" D0, "load" D1, "factor" (optional)}]}``. The checker computes
    ``Ω = min (R - F0) / F`` over the group's fuses with ``F > 0`` (``R`` the fuse's strength,
    times its overstrength when ``overstrength`` is true) and checks
    ``D0 + min(factor · max(Ω, omegaMin), cap) · D1`` against each part's strengths (``parts``
    of the certificate, by name; give them an empty ``demand`` if only the group checks them).

    ``states``: ``[{"name", "forces": {fuse name: force}}]``. The parts are then checked at
    these states only (each within the overstrength), in place of every combination: a weaker
    claim, for the states of the intended mechanism.

    ``constraints``: ``[{"name", "terms": [(fuse name, factor)], "lower", "upper"}]`` (either
    limit optional), linear constraints on the fuse forces (an equilibrium, a mechanism). The
    parts are then checked over the forces within the overstrength that satisfy them all, each
    with its ``multipliers`` (``{"upper": [(constraint name, y)], "lower": [...]}``), computed by
    ``constraint_multipliers`` (SciPy) for the parts that do not give them.

    ``columns``: write the demands, the constraints' terms and the multipliers as matrices
    (``demandMatrix``, ``constraintMatrix``, ``multiplierMatrix``), one column per fuse or
    constraint: the same certificate, whose large matrices ``with_array_files`` can move to
    array files."""
    def fuse(u):
        o = {"name": u["name"], "strength": _rat(Fraction(u["strength"]))}
        if "reverse" in u:
            o["reverse"] = _rat(Fraction(u["reverse"]))
        if "overstrength" in u:
            o["overstrength"] = _rat(Fraction(u["overstrength"]))
        return o

    order = {u["name"]: k for k, u in enumerate(fuses)}

    def part(p):
        merged: dict = {}
        for n, a in p["demand"]:  # each fuse once, in the order of the fuses
            merged[n] = merged.get(n, Fraction(0)) + Fraction(a)
        terms = sorted(merged.items(), key=lambda t: order[t[0]])
        o = {"name": p["name"],
             "demand": [{"fuse": n, "factor": _rat(a)} for n, a in terms],
             "strength": _rat(Fraction(p["strength"]))}
        if p.get("oneSided"):
            o["oneSided"] = True
        if "other" in p:
            o["other"] = _rat(Fraction(p["other"]))
        if "reverse" in p:
            o["reverse"] = _rat(Fraction(p["reverse"]))
        m = p.get("multipliers")
        if m:
            o["multipliers"] = {side: [{"constraint": n, "multiplier": _rat(Fraction(y))}
                                       for n, y in m[side]] for side in ("upper", "lower")
                                if m.get(side)}
        return o

    def opt(d, keys):
        return {k: _rat(Fraction(d[k])) for k in keys if d.get(k) is not None}

    if constraints:
        missing = [p for p in parts if "multipliers" not in p]
        if missing:
            ms = constraint_multipliers(fuses, missing, constraints, overstrength)
            filled = {id(p): m for p, m in zip(missing, ms)}
            parts = [dict(p, multipliers=filled[id(p)]) if id(p) in filled else p
                     for p in parts]
    cert = {"kind": "capacity-design", "overstrength": _rat(Fraction(overstrength)),
            "fuses": [fuse(u) for u in fuses], "parts": [part(p) for p in parts]}
    if amplified:
        groups = []
        for g in amplified:
            o = {"name": g["name"], "factor": _rat(Fraction(g["factor"])),
                 **opt(g, ["omegaMin", "cap"])}
            if g.get("overstrength"):
                o["overstrength"] = True
            o["fuses"] = [{"fuse": u["fuse"], "force": _rat(Fraction(u["force"])),
                           **opt(u, ["offset"])} for u in g["fuses"]]
            o["parts"] = [{"part": p["part"], "base": _rat(Fraction(p["base"])),
                           "load": _rat(Fraction(p["load"])), **opt(p, ["factor"])}
                          for p in g["parts"]]
            groups.append(o)
        cert["amplified"] = groups
    if states:
        cert["states"] = [{"name": st["name"],
                           "forces": {n: _rat(Fraction(v)) for n, v in st["forces"].items()}}
                          for st in states]
    if constraints:
        cert["constraints"] = []
        for c in constraints:
            merged: dict = {}
            for n, a in c["terms"]:
                merged[n] = merged.get(n, Fraction(0)) + Fraction(a)
            o = {"name": c["name"],
                 "terms": [{"fuse": n, "factor": _rat(a)}
                           for n, a in sorted(merged.items(), key=lambda t: order[t[0]])]}
            o.update(opt(c, ["lower", "upper"]))
            cert["constraints"].append(o)
    return _columns(cert) if columns else cert


def _columns(cert: dict) -> dict:
    """``cert`` with its demands, constraint terms and multipliers as matrices."""
    fuses = [u["name"] for u in cert["fuses"]]
    cons = [c["name"] for c in cert.get("constraints", [])]

    def row(terms, names, key, value):
        r = [0] * len(names)
        at = {n: i for i, n in enumerate(names)}
        for t in terms:
            r[at[t[key]]] = t[value]
        return r

    out = dict(cert)
    out["parts"] = [{k: v for k, v in p.items() if k not in ("demand", "multipliers")}
                    for p in cert["parts"]]
    out["demandMatrix"] = [row(p.get("demand", []), fuses, "fuse", "factor")
                           for p in cert["parts"]]
    if cons:
        out["constraints"] = [{k: v for k, v in c.items() if k != "terms"}
                              for c in cert["constraints"]]
        out["constraintMatrix"] = [row(c["terms"], fuses, "fuse", "factor")
                                   for c in cert["constraints"]]
        mm = {side: [row(p.get("multipliers", {}).get(side, []), cons, "constraint",
                         "multiplier") for p in cert["parts"]]
              for side in ("upper", "lower")
              if any(p.get("multipliers", {}).get(side) for p in cert["parts"])}
        if mm:
            out["multiplierMatrix"] = mm
    return out


def interaction_parts(name: str, axial: Sequence, moment: Sequence, sides: Sequence,
                      axial_other=0, moment_other=0) -> list[dict]:
    """Protected parts for a member whose axial force ``N`` and moment ``M`` must stay in a
    polygon (an interaction domain, or a polygon inside it): one one-sided part per side
    ``(a, b, c)``, meaning ``a N + b M <= c``. ``axial`` and ``moment`` are the terms
    ``(fuse name, factor)`` of ``N`` and ``M``; ``axial_other`` and ``moment_other`` their parts
    from other actions. The sides are the user's: from a cited code's interaction formula, or
    from points of the section's domain (``rc-interaction``)."""
    parts = []
    for k, (a, b, c) in enumerate(sides):
        a, b = Fraction(a), Fraction(b)
        demand = ([(n, a * Fraction(f)) for n, f in axial]
                  + [(n, b * Fraction(f)) for n, f in moment])
        parts.append({"name": f"{name} side {k}", "demand": demand,
                      "other": a * Fraction(axial_other) + b * Fraction(moment_other),
                      "strength": c, "oneSided": True})
    return parts
