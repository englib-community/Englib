"""Producers of the certificates of the practice field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "assembly_order_certificate",
    "availability_certificate",
    "budget_certificate",
    "calibration_chain_certificate",
    "capacity_certificate",
    "derating_certificate",
    "end_of_life_certificate",
    "fault_spread_certificate",
    "fmea_certificate",
    "mix_ups_certificate",
    "operating_range_certificate",
    "requirements_certificate",
    "risk_certificate",
    "risk_reserve_certificate",
    "single_points_certificate",
    "spanner_direction",
    "spanner_swing_certificate",
    "spares_certificate",
    "testability_certificate",
    "tool_room_certificate",
    "trade_off_certificate",
    "uncertainty_budget_certificate",
]


def capacity_certificate(*, capacity, demand) -> dict:
    """A ``capacity`` certificate (any unit, the same for capacity and demand of an item)."""
    return {"kind": "capacity", "capacity": [_rat(Fraction(x)) for x in capacity], "demand": [_rat(Fraction(x)) for x in demand]}


def risk_reserve_certificate(*, probability, cost, reserve) -> dict:
    """A ``risk-reserve`` certificate (fraction, currency, currency)."""
    return {"kind": "risk-reserve", "probability": [_rat(Fraction(x)) for x in probability], "cost": [_rat(Fraction(x)) for x in cost], "reserve": _rat(Fraction(reserve))}


def budget_certificate(items, *, quantity, unit) -> dict:
    """A ``budget`` certificate: ``items`` is a list of dicts with ``name``, ``own`` and, if
    needed, ``parent`` (listed before), ``margin`` (fraction), ``allocation`` and ``total``."""
    out = []
    for it in items:
        d = {"name": it["name"]}
        if it.get("parent") is not None:
            d["parent"] = it["parent"]
        d["own"] = _rat(Fraction(it["own"]))
        for k in ("margin", "allocation", "total"):
            if it.get(k) is not None:
                d[k] = _rat(Fraction(it[k]))
        out.append(d)
    return {"kind": "budget", "quantity": quantity, "unit": unit, "items": out}


def requirements_certificate(requirements) -> dict:
    """A ``requirements`` certificate: a list of dicts with ``id``, ``text`` and, if needed,
    ``parent`` (listed before) and ``evidence``: dicts with ``method`` (``certificate``,
    ``test``, ``analysis``, ``inspection``, ``demonstration``), ``ref`` and, except for
    certificates, ``status`` (``passed``, ``failed``, ``open``)."""
    out = []
    for r in requirements:
        d = {"id": r["id"], "text": r["text"]}
        if r.get("parent") is not None:
            d["parent"] = r["parent"]
        if r.get("evidence"):
            d["evidence"] = [dict(e) for e in r["evidence"]]
        out.append(d)
    return {"kind": "requirements", "requirements": out}


def fmea_certificate(parts, modes, *, scale, severity_level, rpn_level, method=None) -> dict:
    """An ``fmea`` certificate. ``modes`` is a list of dicts with ``part``, ``mode``,
    ``effect``, ``severity``, ``occurrence``, ``detection`` and, if any, ``action`` and
    ``after`` (a dict of the three ratings expected after the action)."""
    c = {"kind": "fmea"}
    if method is not None:
        c["method"] = method
    c.update({"scale": scale, "severityLevel": severity_level, "rpnLevel": rpn_level,
              "parts": list(parts), "modes": [dict(m) for m in modes]})
    return c


def derating_certificate(parts, *, rule=None, strict=None) -> dict:
    """A ``derating`` certificate. ``parts`` is a list of dicts with ``name``, ``quantity``,
    ``unit``, ``rating``, ``load``, ``factor`` and, if known, ``status`` (``active``,
    ``nrnd``, ``obsolete``)."""
    c = {"kind": "derating"}
    if rule is not None:
        c["rule"] = rule
    if strict is not None:
        c["strict"] = strict
    out = []
    for p in parts:
        d = {"name": p["name"], "quantity": p["quantity"], "unit": p["unit"]}
        for k in ("rating", "load", "factor"):
            d[k] = _rat(Fraction(p[k]))
        if p.get("status") is not None:
            d["status"] = p["status"]
        out.append(d)
    c["parts"] = out
    return c


def operating_range_certificate(zones, parts) -> dict:
    """An ``operating-range`` certificate. ``zones``: dicts with ``name`` and ``conditions``
    (dicts with ``condition``, ``unit``, ``lo``, ``hi``). ``parts``: dicts with ``name``,
    ``zone`` and ``ratings`` (dicts with ``condition``, ``lo``, ``hi``)."""
    def cond(c):
        d = {"condition": c["condition"]}
        if c.get("unit") is not None:
            d["unit"] = c["unit"]
        d["lo"] = _rat(Fraction(c["lo"]))
        d["hi"] = _rat(Fraction(c["hi"]))
        return d
    return {"kind": "operating-range",
            "zones": [{"name": z["name"], "conditions": [cond(c) for c in z["conditions"]]}
                      for z in zones],
            "parts": [{"name": p["name"], "zone": p["zone"],
                       "ratings": [cond(c) for c in p["ratings"]]} for p in parts]}


def fault_spread_certificate(parts, arrows) -> dict:
    """A ``fault-spread`` certificate. ``parts``: dicts with ``name`` and optional booleans
    ``start``, ``barrier``, ``hazard``. ``arrows``: pairs ``(from, to)`` of part names."""
    return {"kind": "fault-spread", "parts": [dict(p) for p in parts],
            "arrows": [[a, b] for a, b in arrows]}


def testability_certificate(faults, tests, *, isolate=None) -> dict:
    """A ``testability`` certificate. ``tests``: dicts with ``name`` and ``sees`` (fault
    names). ``isolate=True``: also require every two faults to be told apart."""
    c = {"kind": "testability", "faults": list(faults),
         "tests": [{"name": t["name"], "sees": list(t["sees"])} for t in tests]}
    if isolate is not None:
        c["isolate"] = bool(isolate)
    return c


def end_of_life_certificate(parts, *, target, counts=("reuse", "recycle"), unit="kg") -> dict:
    """An ``end-of-life`` certificate. ``parts``: dicts with ``name``, ``mass`` and ``route``
    (``"reuse"``, ``"recycle"``, ``"energy"`` or ``"landfill"``). ``target``: a share."""
    return {"kind": "end-of-life", "unit": unit, "target": _rat(Fraction(target)),
            "counts": list(counts),
            "parts": [{"name": p["name"], "mass": _rat(Fraction(p["mass"])), "route": p["route"]}
                      for p in parts]}


def mix_ups_certificate(parts, *, zones=None) -> dict:
    """A ``mix-ups`` certificate. ``parts``: dicts with ``name``, ``fit`` and ``way``
    (``"any"``, ``"keyed"`` or ``"unkeyed"``). ``zones``: a dict from zone name to part
    names; all parts in one zone if left out."""
    c = {"kind": "mix-ups",
         "parts": [{"name": p["name"], "fit": p["fit"], "way": p["way"]} for p in parts]}
    if zones is not None:
        c["zones"] = [{"name": z, "parts": list(ps)} for z, ps in zones.items()]
    return c


def trade_off_certificate(criteria, options, *, chosen) -> dict:
    """A ``trade-off`` certificate. ``criteria``: dicts with ``name``, ``better`` (``"lower"``
    or ``"higher"``) and optional ``unit``. ``options``: a dict from name to the list of
    values, one per criterion."""
    crit = []
    for c in criteria:
        d = {"name": c["name"], "better": c["better"]}
        if c.get("unit"):
            d["unit"] = c["unit"]
        crit.append(d)
    return {"kind": "trade-off", "criteria": crit, "chosen": chosen,
            "options": [{"name": n, "values": [_rat(Fraction(x)) for x in vals]}
                        for n, vals in options.items()]}


def single_points_certificate(parts, links, *, source, target, redundant=None) -> dict:
    """A ``single-points`` certificate. ``links``: pairs of part names (both ways)."""
    c = {"kind": "single-points", "parts": list(parts),
         "links": [[a, b] for a, b in links], "source": source, "target": target}
    if redundant is not None:
        c["redundant"] = bool(redundant)
    return c


def calibration_chain_certificate(steps, *, unit, coverage) -> dict:
    """A ``calibration-chain`` certificate. ``steps``, from the reference down: dicts with
    ``name``, ``u`` and optional ``limit``."""
    out = []
    for s in steps:
        d = {"name": s["name"], "u": _rat(Fraction(s["u"]))}
        if s.get("limit") is not None:
            d["limit"] = _rat(Fraction(s["limit"]))
        out.append(d)
    return {"kind": "calibration-chain", "unit": unit, "coverage": _rat(Fraction(coverage)),
            "steps": out}


def uncertainty_budget_certificate(sources, *, quantity, unit, coverage, limit) -> dict:
    """An ``uncertainty-budget`` certificate. ``sources``: dicts with ``name``, ``u`` (standard
    uncertainty) and optional ``sensitivity``."""
    out = []
    for s in sources:
        d = {"name": s["name"], "u": _rat(Fraction(s["u"]))}
        if s.get("sensitivity") is not None:
            d["sensitivity"] = _rat(Fraction(s["sensitivity"]))
        out.append(d)
    return {"kind": "uncertainty-budget", "quantity": quantity, "unit": unit,
            "coverage": _rat(Fraction(coverage)), "limit": _rat(Fraction(limit)),
            "sources": out}


def tool_room_certificate(tools, fasteners, obstacles, *, unit) -> dict:
    """A ``tool-room`` certificate. ``tools``: ``name``, ``radius``, ``length``;
    ``fasteners``: ``name``, ``x``, ``y``, ``tool``, ``headroom``; ``obstacles``: ``name``,
    ``x``, ``y``, ``radius``."""
    def rats(d, keys):
        return {k: (_rat(Fraction(d[k])) if k in keys else d[k]) for k in d}
    return {"kind": "tool-room", "unit": unit,
            "tools": [rats(t, ("radius", "length")) for t in tools],
            "fasteners": [rats(f, ("x", "y", "headroom")) for f in fasteners],
            "obstacles": [rats(o, ("x", "y", "radius")) for o in obstacles]}


def spanner_direction(degrees, digits=6) -> dict:
    """The direction at ``degrees`` (counterclockwise from ``x``), as ``{"x", "y"}`` rounded
    to ``digits`` decimal places. The certificate proves the swing between the directions it
    is given, so the rounding only moves the swing by a tiny angle."""
    import math
    scale = 10 ** digits
    rad = math.radians(degrees)
    return {"x": _rat(Fraction(round(math.cos(rad) * scale), scale)),
            "y": _rat(Fraction(round(math.sin(rad) * scale), scale))}


def spanner_swing_certificate(spanners, fasteners, obstacles, *, unit) -> dict:
    """A ``spanner-swing`` certificate. ``spanners``: ``name``, ``length``, ``width``;
    ``fasteners``: ``name``, ``x``, ``y``, ``spanner``, and the swing as ``start`` and
    ``finish`` directions (``(x, y)`` pairs) or as ``startDeg`` and ``finishDeg`` angles;
    ``obstacles``: ``name``, ``x``, ``y``, ``radius``."""
    def rats(d, keys):
        return {k: (_rat(Fraction(d[k])) if k in keys else d[k]) for k in d}
    def site(f):
        out = rats({k: v for k, v in f.items() if k not in
                    ("start", "finish", "startDeg", "finishDeg")}, ("x", "y"))
        for key in ("start", "finish"):
            if key + "Deg" in f:
                out[key] = spanner_direction(f[key + "Deg"])
            else:
                x, y = f[key]
                out[key] = {"x": _rat(Fraction(x)), "y": _rat(Fraction(y))}
        return out
    return {"kind": "spanner-swing", "unit": unit,
            "spanners": [rats(s, ("length", "width")) for s in spanners],
            "fasteners": [site(f) for f in fasteners],
            "obstacles": [rats(o, ("x", "y", "radius")) for o in obstacles]}


def assembly_order_certificate(parts, in_the_way, *, order=None, reach=None) -> dict:
    """An ``assembly`` certificate. ``in_the_way``: pairs ``(part, blocker)``, the blocker
    being in the way of the part."""
    out = {"kind": "assembly", "parts": list(parts),
           "inTheWay": [{"part": a, "blocker": b} for a, b in in_the_way]}
    if order is not None:
        out["order"] = list(order)
    if reach is not None:
        out["reach"] = list(reach)
    return out


def availability_certificate(parts, *, time_unit, target) -> dict:
    """An ``availability`` certificate. ``parts``: dicts with ``name``, ``mtbf``, ``mttr`` and
    optional ``copies``."""
    out = []
    for p in parts:
        d = {"name": p["name"], "mtbf": _rat(Fraction(p["mtbf"])),
             "mttr": _rat(Fraction(p["mttr"]))}
        if p.get("copies") is not None:
            d["copies"] = int(p["copies"])
        out.append(d)
    return {"kind": "availability", "timeUnit": time_unit, "target": _rat(Fraction(target)),
            "parts": out}


def spares_certificate(parts, *, time_unit, period, target) -> dict:
    """A ``spares`` certificate. ``parts``: dicts with ``name``, ``in_service`` (count),
    ``rate`` (failures per part per time unit) and ``stock`` (count)."""
    return {"kind": "spares", "timeUnit": time_unit, "period": _rat(Fraction(period)),
            "target": _rat(Fraction(target)),
            "parts": [{"name": p["name"], "inService": int(p["in_service"]),
                       "rate": _rat(Fraction(p["rate"])), "stock": int(p["stock"])}
                      for p in parts]}


def risk_certificate(parts, causes, *, limit) -> dict:
    """A ``risk`` certificate: ``parts`` are chances of failure, ``causes`` sets of parts that must
    all fail for the accident."""
    return {"kind": "risk", "parts": [_rat(Fraction(x)) for x in parts],
            "causes": [list(c) for c in causes], "limit": _rat(Fraction(limit))}
