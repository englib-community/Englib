"""Producers for ``grid-cascade``: cascading outages of a power grid in the DC model.

The cascade is followed exactly (fractions): after the lines lost, solve the power flow, trip
every line over its limit, and again, until no line is over its limit. An island without the
slack bus is balanced by an automatic scheme: generation is cut, or load shed, in proportion,
from the base injections. Plain Python; one exact solve per stage.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from ._common import _rat, gauss_solve

__all__ = ["grid_cascade", "grid_cascade_certificate"]


def _islands(n: int, lines, out: set) -> list[int]:
    """The island of each bus: the buses joined by lines in service."""
    comp = list(range(n))

    def find(x):
        while comp[x] != x:
            comp[x] = comp[comp[x]]
            x = comp[x]
        return x

    for j, (u, v, *_) in enumerate(lines):
        if j not in out:
            comp[find(u)] = find(v)
    return [find(i) for i in range(n)]


def _balance(base, island, slack) -> list[Fraction]:
    """Injections after the scheme: in each island without the slack, generation is cut (if
    it exceeds the load) or load shed (if the load exceeds it), in proportion."""
    P = list(base)
    groups: dict = {}
    for i, c in enumerate(island):
        groups.setdefault(c, []).append(i)
    for c, buses in groups.items():
        if island[slack] == c:
            continue
        gen = sum((P[i] for i in buses if P[i] > 0), Fraction(0))
        load = -sum((P[i] for i in buses if P[i] < 0), Fraction(0))
        if gen > load:
            f = load / gen
            for i in buses:
                if P[i] > 0:
                    P[i] *= f
        elif load > gen:
            f = gen / load
            for i in buses:
                if P[i] < 0:
                    P[i] *= f
    return P


def _angles(n, lines, out, island, slack, P) -> list[Fraction]:
    """Exact angles: in each island, angle 0 at the slack or at its first bus, and Kirchhoff's
    law at every other bus."""
    ref = {}
    for i in range(n):
        ref.setdefault(island[i], i)
    ref[island[slack]] = slack
    refs = set(ref.values())
    others = [i for i in range(n) if i not in refs]
    pos = {i: k for k, i in enumerate(others)}
    B = [[Fraction(0)] * len(others) for _ in others]
    for j, (u, v, b, _) in enumerate(lines):
        if j in out:
            continue
        b = Fraction(b)
        for x, y in ((u, v), (v, u)):
            if x in pos:
                B[pos[x]][pos[x]] += b
                if y in pos:
                    B[pos[x]][pos[y]] -= b
    theta = gauss_solve(B, [Fraction(P[i]) for i in others]) if others else []
    angles = [Fraction(0)] * n
    for i, t in zip(others, theta):
        angles[i] = t
    return angles


def grid_cascade(lines: Sequence[tuple], slack: int, injections: Sequence, initial: Sequence[int],
                 max_stages: int | None = None):
    """Follow the cascade after the lines ``initial`` are lost. ``lines`` are ``(u, v,
    susceptance, limit)``. Returns the stages (lines out, injections, angles, flows) and the
    load shed at the end."""
    n = len(injections)
    base = [Fraction(p) for p in injections]
    out = set(initial)
    stages = []
    for _ in range(max_stages or len(lines) + 1):
        island = _islands(n, lines, out)
        P = _balance(base, island, slack)
        theta = _angles(n, lines, out, island, slack, P)
        flows = [Fraction(0) if j in out else Fraction(b) * (theta[u] - theta[v])
                 for j, (u, v, b, _) in enumerate(lines)]
        stages.append({"out": sorted(out), "injections": P, "angles": theta, "flows": flows})
        trips = {j for j, (*_, lim) in enumerate(lines)
                 if j not in out and abs(flows[j]) > Fraction(lim)}
        if not trips:
            break
        out |= trips
    else:
        raise ValueError("the cascade did not stop within max_stages")
    last = stages[-1]["injections"]
    shed = sum((last[i] - base[i] for i in range(n) if i != slack and base[i] < 0), Fraction(0))
    return stages, shed


def _slack_injection(lines, out, flows, slack) -> Fraction:
    s = Fraction(0)
    for j, (u, v, *_) in enumerate(lines):
        if j not in out:
            s += flows[j] if u == slack else -flows[j] if v == slack else 0
    return s


def grid_cascade_certificate(lines: Sequence[tuple], slack: int, injections: Sequence,
                             initial: Sequence[int], slack_range: tuple | None = None,
                             max_shed=None) -> dict:
    """A ``grid-cascade`` certificate. Without ``slack_range`` or ``max_shed``, the certificate
    claims the range of the slack's injection and the load shed that the cascade reaches."""
    stages, shed = grid_cascade(lines, slack, injections, initial)
    sl = [_slack_injection(lines, set(s["out"]), s["flows"], slack) for s in stages]
    lo, hi = slack_range if slack_range is not None else (min(sl), max(sl))
    return {"kind": "grid-cascade",
            "lines": [{"u": u, "v": v, "susceptance": _rat(Fraction(b)),
                       "limit": _rat(Fraction(lim))} for u, v, b, lim in lines],
            "slack": slack, "injections": [_rat(Fraction(p)) for p in injections],
            "initial": list(initial), "slackMin": _rat(Fraction(lo)),
            "slackMax": _rat(Fraction(hi)),
            "maxShed": _rat(Fraction(shed if max_shed is None else max_shed)),
            "stages": [{"injections": [_rat(p) for p in s["injections"]],
                        "angles": [_rat(t) for t in s["angles"]]} for s in stages]}
