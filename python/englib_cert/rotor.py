"""Producers of `critical-speeds` certificates: a rotor with gyroscopic discs has no critical speed
in a range, or all its critical speeds are located."""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _rat
from .frequency_response import read_fraction

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "critical_speeds",
    "critical_speeds_certificate",
    "whirl_frequencies",
]

#: rad/s in one unit of speed.
_RAD = {"rad/s": 1.0, "Hz": 2 * math.pi, "rpm": 2 * math.pi / 60}

#: Halvings of a search.
_STEPS = 60


def _negatives(A: list[list[float]]) -> int:
    """How many eigenvalues of a symmetric matrix are negative (signs of the pivots, floating
    point)."""
    A = [list(row) for row in A]
    n, count = len(A), 0
    for c in range(n):
        d = A[c][c]
        count += d < 0
        if d == 0:
            continue
        for r in range(c + 1, n):
            f = A[r][c] / d
            if f:
                for k in range(c + 1, n):
                    A[r][k] -= f * A[c][k]
    return count


def _float(X) -> list[list[float]]:
    return [[float(read_fraction(x)) for x in row] for row in X]


def _combined(M, G, K, a: float, b: float, planes: str) -> list[list[float]]:
    """``K − a M + b G`` for one plane, or its real form of twice the size for different planes."""
    n = len(M)
    D = [[K[i][j] - a * M[i][j] for j in range(n)] for i in range(n)]
    if planes == "same":
        return [[D[i][j] + b * G[i][j] for j in range(n)] for i in range(n)]
    B = [[b * G[i][j] for j in range(n)] for i in range(n)]
    return [D[i] + [-x for x in B[i]] for i in range(n)] + [B[i] + D[i] for i in range(n)]


def _crossings(count, top: float, each: int) -> list[float]:
    """The points of ``[0, top]`` where ``count`` grows (by ``each`` at a time), by halving."""
    out = []
    for k in range(each, count(top) + 1, each):
        lo, hi = 0.0, top
        for _ in range(_STEPS):
            mid = (lo + hi) / 2
            lo, hi = (lo, mid) if count(mid) >= k else (mid, hi)
        out.append(hi)
    return out


def _directions(planes: str) -> dict[str, float]:
    if planes not in ("same", "different"):
        raise ValueError(f"planes: expected 'same' or 'different', got {planes!r}")
    return {"forward": 1.0, "backward": -1.0} if planes == "same" else {"any": 1.0}


def whirl_frequencies(M, G, K, speed, planes: str = "same", unit: str = "rpm") -> dict:
    """The whirl frequencies at one speed, lowest first, in the same unit as the speed (floating
    point): the points of a Campbell diagram. The keys are ``"forward"`` and ``"backward"``, or
    ``"any"`` when the planes are different."""
    M, G, K = _float(M), _float(G), _float(K)
    omega = float(speed) * _RAD[unit]
    each = 1 if planes == "same" else 2
    out = {}
    for name, d in _directions(planes).items():
        count = lambda w: _negatives(_combined(M, G, K, w * w, d * w * omega, planes))
        top = 1.0
        while count(top) < each * len(M):
            top *= 2
        out[name] = [w / _RAD[unit] for w in _crossings(count, top, each)]
    return out


def critical_speeds(M, G, K, up_to, whirl: str = "forward", planes: str = "same",
                    unit: str = "rpm", multiple=1) -> list[float]:
    """The critical speeds up to ``up_to``, lowest first (floating point): the speeds at which a
    whirl has ``multiple`` times the frequency of the rotation."""
    M, G, K = _float(M), _float(G), _float(K)
    d, s = _directions(planes)[whirl], float(multiple)
    count = lambda w: _negatives(_combined(M, G, K, (s * w) ** 2, d * s * w * w, planes))
    each = 1 if planes == "same" else 2
    return [w / _RAD[unit] for w in _crossings(count, float(up_to) * _RAD[unit], each)]


def _stiffened(K, uncertain, end: str) -> list[list[Fraction]]:
    """The stiffness with every uncertain value at one end of its range."""
    K = [[read_fraction(x) for x in row] for row in K]
    for u in uncertain:
        p = read_fraction(u[end])
        K = [[x + p * read_fraction(a) for x, a in zip(r, s)] for r, s in zip(K, u["K"])]
    return K


def critical_speeds_certificate(M, G, K, claims, planes: str = "same", unit: str = "rpm",
                                uncertain=(), multiple=1, width=Fraction(1, 1000),
                                digits: int = 3) -> dict:
    """A ``critical-speeds`` certificate.

    ``claims`` is a list of ``{"whirl": w, "clear": [low, high]}`` (no critical speed in this
    range) and ``{"whirl": w, "upTo": top}`` (all the critical speeds up to ``top``: their ranges
    are found here, a fraction ``width`` wide on each side, rounded to ``digits`` decimals).
    ``uncertain`` is a list of ``{"name", "lo", "hi", "K"}``: a value ``p`` adds ``p K`` to the
    stiffness.

    Raises ``ValueError`` when a range is not clear, with a critical speed in it."""
    m = lambda X: [[_rat(read_fraction(x)) for x in row] for row in X]
    low, high = _stiffened(K, uncertain, "lo"), _stiffened(K, uncertain, "hi")
    out = []
    for c in claims:
        w = c["whirl"]
        at = lambda k, top: critical_speeds(M, G, k, top, w, planes, unit, multiple)
        if "clear" in c:
            a, b = (read_fraction(x) for x in c["clear"])
            first, last = at(low, b), at(high, b)
            for x in first + last:
                if a <= x <= b:
                    raise ValueError(f"a critical speed ({w}) lies near {x:.6g} {unit}, between "
                                     f"{float(a):g} and {float(b):g}")
            if len(first) != len(last):
                raise ValueError(f"a critical speed ({w}) crosses the range for some of the "
                                 "uncertain values")
            out.append({"whirl": w, "clear": [_rat(a), _rat(b)]})
            continue
        top = read_fraction(c["upTo"])
        first, last = at(low, top), at(high, top)
        if len(first) != len(last):
            raise ValueError(f"upTo: for some of the uncertain values, a critical speed ({w}) "
                             f"passes {float(top):g} {unit}; choose another limit")
        grid = 10 ** digits
        ranges: list[list[Fraction]] = []
        for x, y in zip(first, last):
            a = Fraction(math.floor(x * (1 - float(width)) * grid), grid)
            b = min(top, Fraction(math.ceil(y * (1 + float(width)) * grid), grid))
            if ranges and a <= ranges[-1][1]:
                ranges[-1][1] = max(ranges[-1][1], b)
            else:
                ranges.append([a, b])
        out.append({"whirl": w, "critical": [[_rat(a), _rat(b)] for a, b in ranges],
                    "upTo": _rat(top)})
    cert = {"kind": "critical-speeds", "planes": planes, "M": m(M), "G": m(G), "K": m(K)}
    if uncertain:
        cert["uncertain"] = [{"name": u["name"], "lo": _rat(read_fraction(u["lo"])),
                              "hi": _rat(read_fraction(u["hi"])), "K": m(u["K"])}
                             for u in uncertain]
    cert["unit"] = unit
    if read_fraction(multiple) != 1:
        cert["multiple"] = _rat(read_fraction(multiple))
    cert["claims"] = out
    return cert
