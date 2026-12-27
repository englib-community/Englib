"""The ``stress-field`` certificate: the stresses of a finite element result against a strength
criterion, at every point and for every combination of the load cases' factors in their ranges.

The certificate holds the stresses themselves (or names their NumPy files); the Lean checker
computes everything else exactly (``Englib.Mechanical.Strength.StressField``). A Python float is
taken as the exact value of its binary64 number.

``stress_field_peak`` computes in floating point, from the principal stresses, how much of the
limits the worst point uses: an independent estimate, not trusted, useful to choose a limit.
"""

from __future__ import annotations

import hashlib
import io
import itertools
import math
from fractions import Fraction
from pathlib import Path

from ._common import _rat
from .arrays import array_file

__all__ = ["STRESS_COMPONENTS", "STRESS_CRITERIA", "principal_stresses", "stress_field_certificate",
           "stress_field_peak"]

#: The components of a stress in three dimensions, in the order used here when none is given.
STRESS_COMPONENTS = ("xx", "yy", "zz", "xy", "yz", "xz")
#: The limits of each criterion.
STRESS_CRITERIA = {"von-mises": ("limit",), "tresca": ("limit",),
                   "principal": ("tension", "compression"), "drucker-prager": ("alpha", "limit")}


def _is_numpy(a) -> bool:
    return hasattr(a, "dtype") and hasattr(a, "tobytes")


def _table(stress, directory, name):
    """The JSON value of a table of stresses: a reference to a file if ``directory`` is given."""
    if isinstance(stress, dict):                       # already a reference to a file
        return stress
    if directory is not None:
        path = Path(directory) / name
        path.parent.mkdir(parents=True, exist_ok=True)
        if not _is_numpy(stress):
            return array_file(directory, name, [[float(x) for x in row] for row in stress])
        import numpy as np
        out = io.BytesIO()
        np.save(out, stress, allow_pickle=False)
        path.write_bytes(out.getvalue())
        return {"file": name, "sha256": hashlib.sha256(out.getvalue()).hexdigest()}
    if _is_numpy(stress):
        stress = stress.tolist()
    return [[_rat(Fraction(x)) for x in row] for row in stress]


def stress_field_certificate(criterion, cases, *, limit=None, tension=None, compression=None,
                             alpha=None, components=STRESS_COMPONENTS, ids=None, unit=None,
                             name=None, directory=None, folder="arrays"):
    """A ``stress-field`` certificate.

    ``criterion`` is a key of ``STRESS_CRITERIA``, with its limits. ``cases`` maps the name of each
    load case to its stresses (one row per point, one column per name of ``components``; nested
    lists or a NumPy array), or to a pair ``(stresses, (least, greatest))`` with the range of its
    factor, 1 when none is given. ``ids`` are the numbers of the points in the model, for the
    messages. With ``directory``, the stresses are written to NumPy files there, in ``folder``:
    save the certificate in the same directory."""
    if criterion not in STRESS_CRITERIA:
        raise ValueError(f"criterion: one of {sorted(STRESS_CRITERIA)}")
    if not cases:
        raise ValueError("cases: at least one load case")
    cert = {"kind": "stress-field", "criterion": criterion}
    given = {"limit": limit, "tension": tension, "compression": compression, "alpha": alpha}
    for key, v in given.items():
        if v is None:
            continue
        if key not in STRESS_CRITERIA[criterion]:
            raise ValueError(f"{key}: not a limit of the criterion {criterion}")
        cert[key] = _rat(Fraction(v))
    cert["components"] = list(components)
    out = []
    for i, (label, c) in enumerate(cases.items()):
        stress, factor = c if isinstance(c, tuple) else (c, None)
        entry = {"name": label, "stress": _table(stress, directory, f"{folder}/stress{i}.npy")}
        if factor is not None:
            entry["factor"] = [_rat(Fraction(x)) for x in factor]
        out.append(entry)
    cert["cases"] = out
    for key, v in (("ids", None if ids is None else [int(x) for x in ids]), ("unit", unit),
                   ("name", name)):
        if v is not None:
            cert[key] = v
    return cert


def principal_stresses(xx, yy, zz, xy=0.0, yz=0.0, xz=0.0):
    """The three principal stresses, greatest first, in floating point (the closed formula with
    the angle of Lode)."""
    m = (xx + yy + zz) / 3
    a, b, c = xx - m, yy - m, zz - m
    j2 = (a * a + b * b + c * c) / 2 + xy * xy + yz * yz + xz * xz
    if j2 <= 0:
        return m, m, m
    j3 = a * b * c + 2 * xy * yz * xz - a * yz * yz - b * xz * xz - c * xy * xy
    r = math.sqrt(j2 / 3)
    t = math.acos(max(-1.0, min(1.0, j3 / (2 * r ** 3)))) / 3
    return tuple(m + 2 * r * math.cos(t - 2 * math.pi * k / 3) for k in (0, 1, 2))


def _use(criterion, limits, s):
    """The share of the limits that the state ``s`` uses, in floating point."""
    p = principal_stresses(*s)
    hi, lo = max(p), min(p)
    if criterion == "tresca":
        return (hi - lo) / limits["limit"]
    if criterion == "principal":
        return max([0.0] + [hi / limits["tension"]] * ("tension" in limits) +
                   [-lo / limits["compression"]] * ("compression" in limits))
    m = sum(p) / 3
    root_j2 = math.sqrt(sum((x - m) ** 2 for x in p) / 2)
    if criterion == "von-mises":
        return math.sqrt(3) * root_j2 / limits["limit"]
    return (limits["alpha"] * 3 * m + root_j2) / limits["limit"]


def stress_field_peak(criterion, cases, *, components=STRESS_COMPONENTS, **limits):
    """The greatest use of the limits over the points and the ends of the factors' ranges, in
    floating point: ``(use, point, {load case: factor})``. ``cases`` as in
    ``stress_field_certificate``. Not trusted: the checker proves it."""
    limits = {k: float(v) for k, v in limits.items() if v is not None}
    data, ranges = [], []
    for c in cases.values():
        stress, factor = c if isinstance(c, tuple) else (c, (1, 1))
        data.append(stress)
        ranges.append(sorted({float(x) for x in factor}))
    at = [list(components).index(n) if n in components else None for n in STRESS_COMPONENTS]
    best = (-math.inf, None, None)
    for p in range(len(data[0])):
        rows = [[0.0 if k is None else float(d[p][k]) for k in at] for d in data]
        for f in itertools.product(*ranges):
            u = _use(criterion, limits, [sum(a * r[k] for a, r in zip(f, rows))
                                         for k in range(6)])
            if u > best[0]:
                best = (u, p, dict(zip(cases, f)))
    return best
