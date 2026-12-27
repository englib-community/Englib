"""The ``fatigue-history`` certificate: the fatigue damage of an irregular load history, by the
four-point rainflow count and Miner's rule, for every stress per unit of load in a range.

The certificate holds the loads, the curve and the limit; the Lean checker counts the cycles and
adds their damages itself (``Englib.Materials.Rainflow``, ``Englib.Materials.FatigueHistory``).
``rainflow_cycles`` is the same count in Python, on exact or floating-point values, and
``fatigue_history_damage`` the damage in floating point, with the curve in logarithmic scales:
estimates, not trusted.
"""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _rat
from .stress_field import _table

__all__ = ["fatigue_history_certificate", "fatigue_history_damage", "rainflow_cycles"]


def _turning(values):
    """The turning points: first, last, and every value where the direction changes."""
    out = []
    for x in values:
        if out and x == out[-1]:
            continue
        if len(out) >= 2 and (out[-2] <= out[-1] <= x or out[-2] >= out[-1] >= x):
            out[-1] = x
        else:
            out.append(x)
    return out


def rainflow_cycles(loads, repeating=False):
    """The full cycles and the half cycles of a history, each a pair of loads: the four-point
    count, with the steps of the residue as half cycles. A history that repeats is first arranged
    to start and end at its greatest load."""
    loads = list(loads)
    if repeating and loads:
        k = loads.index(max(loads))
        loads = loads[k:] + loads[:k] + [loads[k]]
    full, stack = [], []
    for d in _turning(loads):
        while len(stack) >= 3:
            a, b, c = stack[-3:]
            if abs(b - c) <= abs(a - b) and abs(b - c) <= abs(c - d):
                full.append((b, c))
                del stack[-2:]
            else:
                break
        stack.append(d)
    return full, list(zip(stack, stack[1:]))


def _curve(curve):
    """The JSON value of a curve."""
    out = {"stress": curve["stress"]}
    if "points" in curve:
        out["points"] = [[_rat(Fraction(x)) for x in p] for p in curve["points"]]
    else:
        out["constant"] = _rat(Fraction(curve["constant"]))
        out["slope"] = int(curve["slope"])
        out["range"] = [_rat(Fraction(x)) for x in curve["range"]]
    return out


def fatigue_history_certificate(loads, curve, *, limit, repeats=None, scale=None, strength=None,
                                below="as-least", unit=None, name=None, directory=None,
                                file="arrays/loads.npy"):
    """A ``fatigue-history`` certificate.

    ``loads`` in order (a list or a NumPy array); ``repeats`` when the history repeats, end to
    start; ``scale``: the stress for one unit of load, or its range. ``curve``: a dict with
    ``stress`` (``"range"`` or ``"amplitude"``) and either ``constant``, ``slope`` and ``range``
    (life ``constant / S ** slope``) or ``points`` (pairs of stress and life, rising stress).
    ``strength`` asks for the Goodman correction of the mean stress. ``below``: what cycles below
    the curve do, ``"as-least"`` or ``"no-damage"``. With ``directory``, the loads go to a NumPy
    file there."""
    if directory is None:
        values = [_rat(Fraction(x)) for x in
                  (loads.tolist() if hasattr(loads, "tolist") else loads)]
    elif hasattr(loads, "dtype"):
        values = _table(loads, directory, file)
    else:
        from pathlib import Path

        from .arrays import array_file
        (Path(directory) / file).parent.mkdir(parents=True, exist_ok=True)
        values = array_file(directory, file, [float(x) for x in loads])
    cert = {"kind": "fatigue-history", "loads": values}
    if repeats is not None:
        cert["repeats"] = int(repeats)
    if scale is not None:
        pair = scale if isinstance(scale, (tuple, list)) else (scale, scale)
        cert["scale"] = [_rat(Fraction(x)) for x in pair]
    cert["curve"] = _curve(curve)
    cert["belowCurve"] = below
    cert["meanStress"] = "none" if strength is None else "goodman"
    if strength is not None:
        cert["strength"] = _rat(Fraction(strength))
    cert["limit"] = _rat(Fraction(limit))
    for key, v in (("unit", unit), ("name", name)):
        if v is not None:
            cert[key] = v
    return cert


def _per_cycle(curve, below, s):
    """The damage of one cycle of stress ``s`` in floating point; infinite above the curve."""
    points = [(float(a), float(b)) for a, b in curve.get("points", ())]
    lo, hi = (points[0][0], points[-1][0]) if points else map(float, curve["range"])
    if s > hi * (1 + 1e-12):
        return math.inf
    if s < lo and below == "no-damage":
        return 0.0
    s = min(max(s, lo), hi)
    if not points:
        return s ** curve["slope"] / float(curve["constant"])
    for (s1, n1), (s2, n2) in zip(points, points[1:]):
        if s <= s2:
            return (s / s1) ** (math.log(n1 / n2) / math.log(s2 / s1)) / n1
    return 1 / points[-1][1]


def fatigue_history_damage(loads, curve, *, repeats=None, scale=1, strength=None,
                           below="as-least"):
    """The damage of the history in floating point at one value of ``scale``, infinite if a cycle
    is outside the curve. Not trusted: the checker proves a bound of it."""
    full, half = rainflow_cycles([float(x) * scale for x in loads], repeats is not None)
    total = 0.0
    for cycles, weight in ((full, 1.0), (half, 0.5)):
        for x, y in cycles:
            a, m = abs(x - y) / 2, (x + y) / 2
            if strength is not None and m > 0:
                if m >= strength:
                    return math.inf
                a /= 1 - m / strength
            total += weight * _per_cycle(curve, below, 2 * a if curve["stress"] == "range" else a)
    return total * (repeats or 1)
