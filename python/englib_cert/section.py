"""Cross-sections bounded by polygons, and the ``polygon-section`` certificate.

A section is an outer ring of corners ``(y, z)`` minus holes (rings inside it). Its area,
centroid and second moments about the centroid are computed exactly here, from the corners as
exact fractions (a float is read as the decimal it prints as: ``0.1`` is ``1/10``); the Lean
checker computes them again, checks that the rings are simple, apart and nested as they should
be, and compares (``Englib.Core.Structure.PolygonSection``).

``Iy = ∫ (z − c_z)²``, ``Iz = ∫ (y − c_y)²``, ``Iyz = ∫ (y − c_y)(z − c_z)``; ``Wy`` and
``Wz`` are ``Iy`` and ``Iz`` divided by the largest distance of a corner from the centroid
along z and along y.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "polygon_section_certificate",
    "section_properties",
]


def _num(x) -> Fraction:
    """An exact number: a float is read as the decimal it prints as."""
    return Fraction(str(x)) if isinstance(x, float) else Fraction(x)


def _ring(points) -> list[tuple[Fraction, Fraction]]:
    return [(_num(y), _num(z)) for y, z in points]


def _moments(ring) -> list[Fraction]:
    """Area, ∫y, ∫z, ∫y², ∫z², ∫yz of a ring (signed: positive when anticlockwise), summed
    over the triangles that its edges make with the origin."""
    m = [Fraction(0)] * 6
    for (y0, z0), (y1, z1) in zip(ring, ring[1:] + ring[:1]):
        c = y0 * z1 - y1 * z0
        m[0] += c / 2
        m[1] += c * (y0 + y1) / 6
        m[2] += c * (z0 + z1) / 6
        m[3] += c * (y0 * y0 + y0 * y1 + y1 * y1) / 12
        m[4] += c * (z0 * z0 + z0 * z1 + z1 * z1) / 12
        m[5] += c * (2 * y0 * z0 + y0 * z1 + y1 * z0 + 2 * y1 * z1) / 24
    return m


def section_properties(outer: Sequence, holes: Sequence[Sequence] = ()) -> dict:
    """Exact area, centroid, ``Iy``, ``Iz``, ``Iyz``, ``Wy`` and ``Wz`` (Fractions), and the
    rings turned the right way (outer anticlockwise, holes clockwise)."""
    rings = [_ring(outer)] + [_ring(h) for h in holes]
    for k, r in enumerate(rings):
        a = _moments(r)[0]
        if (k == 0 and a < 0) or (k > 0 and a > 0):
            rings[k] = r[::-1]
    total = [sum(col) for col in zip(*(_moments(r) for r in rings))]
    A, Y, Z, YY, ZZ, YZ = total
    if A <= 0:
        raise ValueError("the section has no area")
    cy, cz = Y / A, Z / A
    Iy, Iz, Iyz = ZZ - Z * Z / A, YY - Y * Y / A, YZ - Y * Z / A
    far_z = max(abs(z - cz) for _, z in rings[0])
    far_y = max(abs(y - cy) for y, _ in rings[0])
    return {"outer": rings[0], "holes": rings[1:], "area": A, "centroid": (cy, cz),
            "Iy": Iy, "Iz": Iz, "Iyz": Iyz, "Wy": Iy / far_z, "Wz": Iz / far_y}


def polygon_section_certificate(outer: Sequence, holes: Sequence[Sequence] = (),
                                moduli: bool = True) -> dict:
    """A ``polygon-section`` certificate for the section ``outer`` minus ``holes`` (corners
    ``(y, z)``, in any turning direction: they are put the right way here). With
    ``moduli``, the elastic section moduli ``Wy`` and ``Wz`` are claimed too."""
    p = section_properties(outer, holes)
    pts = lambda r: [[_rat(y), _rat(z)] for y, z in r]
    cert = {"kind": "polygon-section", "outer": pts(p["outer"]),
            "holes": [pts(h) for h in p["holes"]], "area": _rat(p["area"]),
            "centroid": [_rat(x) for x in p["centroid"]], "Iy": _rat(p["Iy"]),
            "Iz": _rat(p["Iz"]), "Iyz": _rat(p["Iyz"])}
    if moduli:
        cert["Wy"], cert["Wz"] = _rat(p["Wy"]), _rat(p["Wz"])
    return cert
