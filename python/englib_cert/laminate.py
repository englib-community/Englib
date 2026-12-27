"""The ``laminate`` certificate: no ply of a laminate fails, for every load in given ranges, by
classical laminate theory and a criterion for the first failure.

The certificate holds the materials, the plies and the ranges of the loads; the Lean checker finds
the stiffness and the stresses itself, exactly (``Englib.Materials.Laminate``). ``ply_direction``
finds a direction with fractions, exactly of length 1, next to any angle. ``laminate_stiffness``
and ``laminate_peak`` do the usual calculation in floating point: estimates, not trusted.
"""

from __future__ import annotations

import itertools
import math
from fractions import Fraction

from ._common import _rat

__all__ = ["LAMINATE_CRITERIA", "laminate_certificate", "laminate_peak", "laminate_stiffness",
           "ply_direction"]

LAMINATE_CRITERIA = ("max-stress", "tsai-wu")
#: The numbers of a material: stiffnesses, Poisson's ratio, strengths.
MATERIAL = ("e1", "e2", "g12", "nu12", "xt", "xc", "yt", "yc", "s")
#: The largest denominator of the tangent of half an angle: the direction found is within a
#: billionth of a degree of the angle given.
DENOMINATOR = 10 ** 6


def _exact(x):
    """A number as it is printed: 0.1 is 1/10."""
    return Fraction(repr(x)) if isinstance(x, float) else Fraction(x)


def ply_direction(angle):
    """The cosine and the sine, as fractions with ``c² + s² = 1`` exactly, of a direction next to
    ``angle`` (degrees). 0 and 90 are exact."""
    a = float(angle) % 180                       # a ply at 180 degrees is a ply at 0
    a = a - 180 if a > 90 else a
    t = Fraction(math.tan(math.radians(a) / 2)).limit_denominator(DENOMINATOR)
    return (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)


def _pair(x):
    return x if isinstance(x, (tuple, list)) else (x, x)


def laminate_certificate(criterion, materials, plies, *, forces=(0, 0, 0), moments=(0, 0, 0),
                         name=None):
    """A ``laminate`` certificate.

    ``materials`` maps a name to a dict with ``MATERIAL`` (and ``f12`` for ``"tsai-wu"``); ``plies``
    are ``(material, angle in degrees, thickness)`` from the lower face up. ``forces`` are ``Nx, Ny,
    Nxy`` and ``moments`` ``Mx, My, Mxy`` for a unit of width, each a number or a pair ``(least,
    greatest)``. One system of units: with MPa and mm, forces in N/mm and moments in N."""
    if criterion not in LAMINATE_CRITERIA:
        raise ValueError(f"criterion: one of {LAMINATE_CRITERIA}")
    keys = MATERIAL + (("f12",) if criterion == "tsai-wu" else ())
    cert = {"kind": "laminate", "criterion": criterion,
            "materials": [{"name": n, **{k: _rat(_exact(m[k])) for k in keys}}
                          for n, m in materials.items()],
            "plies": [{"material": m, "thickness": _rat(_exact(t)),
                       "direction": [_rat(x) for x in ply_direction(a)]} for m, a, t in plies]}
    for key, loads in (("forces", forces), ("moments", moments)):
        cert[key] = [[_rat(_exact(v)) for v in _pair(x)] for x in loads]
    if name is not None:
        cert["name"] = name
    return cert


def _q(m):
    """The stiffnesses of a ply along its axes: Q11, Q12, Q22, Q66."""
    e1, e2, nu = float(m["e1"]), float(m["e2"]), float(m["nu12"])
    r = 1 - nu * nu * e2 / e1
    return e1 / r, nu * e2 / r, e2 / r, float(m["g12"])


def _bar(m, angle):
    """The stiffness of a ply in the axes of the laminate, as a 3 by 3 matrix."""
    q11, q12, q22, q66 = _q(m)
    c, s = math.cos(math.radians(angle)), math.sin(math.radians(angle))
    b11 = q11 * c ** 4 + 2 * (q12 + 2 * q66) * c * c * s * s + q22 * s ** 4
    b22 = q11 * s ** 4 + 2 * (q12 + 2 * q66) * c * c * s * s + q22 * c ** 4
    b12 = (q11 + q22 - 4 * q66) * c * c * s * s + q12 * (c ** 4 + s ** 4)
    b66 = (q11 + q22 - 2 * q12 - 2 * q66) * c * c * s * s + q66 * (c ** 4 + s ** 4)
    b16 = (q11 - q12 - 2 * q66) * c ** 3 * s - (q22 - q12 - 2 * q66) * c * s ** 3
    b26 = (q11 - q12 - 2 * q66) * c * s ** 3 - (q22 - q12 - 2 * q66) * c ** 3 * s
    return [[b11, b12, b16], [b12, b22, b26], [b16, b26, b66]]


def _faces(plies):
    """The heights of the faces, from the lower one up, 0 in the middle."""
    z = [-sum(float(t) for _, _, t in plies) / 2]
    for _, _, t in plies:
        z.append(z[-1] + float(t))
    return z


def laminate_stiffness(materials, plies):
    """The 6 by 6 stiffness ``[[A, B], [B, D]]`` of classical laminate theory, in floating point."""
    k = [[0.0] * 6 for _ in range(6)]
    z = _faces(plies)
    for (m, a, _), z1, z2 in zip(plies, z, z[1:]):
        q = _bar(materials[m], a)
        for i, j in itertools.product(range(3), repeat=2):
            k[i][j] += q[i][j] * (z2 - z1)
            k[i][j + 3] += q[i][j] * (z2 ** 2 - z1 ** 2) / 2
            k[i + 3][j] += q[i][j] * (z2 ** 2 - z1 ** 2) / 2
            k[i + 3][j + 3] += q[i][j] * (z2 ** 3 - z1 ** 3) / 3
    return k


def _solve(k, f):
    """The solution of ``k x = f`` by elimination with pivots."""
    n = len(f)
    a = [list(row) + [v] for row, v in zip(k, f)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(a[r][i]))
        a[i], a[p] = a[p], a[i]
        for r in range(n):
            if r != i:
                w = a[r][i] / a[i][i]
                a[r] = [x - w * y for x, y in zip(a[r], a[i])]
    return [a[i][n] / a[i][i] for i in range(n)]


def _value(criterion, m, t):
    """The value of the criterion for the stress ``t`` along the axes of a ply."""
    xt, xc, yt, yc, s = (float(m[k]) for k in ("xt", "xc", "yt", "yc", "s"))
    a, b, c = t
    if criterion == "max-stress":
        return max(a / xt, -a / xc, b / yt, -b / yc, abs(c) / s)
    return ((1 / xt - 1 / xc) * a + (1 / yt - 1 / yc) * b + a * a / (xt * xc) + b * b / (yt * yc)
            + c * c / (s * s) + 2 * float(m["f12"]) * a * b)


def laminate_peak(criterion, materials, plies, *, forces=(0, 0, 0), moments=(0, 0, 0)):
    """The greatest value of the criterion over the faces of the plies and the ends of the ranges of
    the loads, in floating point, with the number of the ply. Not trusted: the checker proves
    it."""
    k, z = laminate_stiffness(materials, plies), _faces(plies)
    best = (-math.inf, None)
    ends = [sorted({float(v) for v in _pair(x)}) for x in (*forces, *moments)]
    for load in itertools.product(*ends):
        d = _solve(k, load)
        for i, (name, a, _) in enumerate(plies):
            m = materials[name]
            q11, q12, q22, q66 = _q(m)
            c, s = math.cos(math.radians(a)), math.sin(math.radians(a))
            for h in (z[i], z[i + 1]):
                ex, ey, g = (d[j] + h * d[j + 3] for j in range(3))
                e1 = c * c * ex + s * s * ey + c * s * g
                e2 = s * s * ex + c * c * ey - c * s * g
                g12 = 2 * c * s * (ey - ex) + (c * c - s * s) * g
                v = _value(criterion, m, (q11 * e1 + q12 * e2, q12 * e1 + q22 * e2, q66 * g12))
                if v > best[0]:
                    best = (v, i)
    return best
