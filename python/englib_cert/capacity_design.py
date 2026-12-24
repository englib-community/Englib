"""Producers for ``capacity-design``: protected parts stronger than what the fuses can deliver.

Each protected part's demand is linear in the fuse forces; with every fuse anywhere within its
overstrength, the extreme demands come from each term at one end of its fuse's range. Exact
fractions; plain Python, linear in the number of terms.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from ._common import _rat

__all__ = ["capacity_design", "capacity_design_certificate", "interaction_parts"]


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


def capacity_design_certificate(fuses: Sequence[dict], parts: Sequence[dict],
                                overstrength, *, amplified: Sequence[dict] | None = None,
                                states: Sequence[dict] | None = None) -> dict:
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
    claim, for the states of the intended mechanism."""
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
        return o

    def opt(d, keys):
        return {k: _rat(Fraction(d[k])) for k in keys if d.get(k) is not None}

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
    return cert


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
