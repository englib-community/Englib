"""Producers of the certificates of the geomatic field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "contour_certificate",
    "parcel_area_certificate",
    "traverse_certificate",
]


def parcel_area_certificate(*, x, y, area) -> dict:
    """A ``parcel-area`` certificate (m, m, m²)."""
    return {"kind": "parcel-area", "x": [_rat(Fraction(x)) for x in x], "y": [_rat(Fraction(x)) for x in y], "area": _rat(Fraction(area))}


def traverse_certificate(*, legs, lengths, corrected) -> dict:
    """A ``traverse`` certificate (m)."""
    return {"kind": "traverse", "legs": [_rat(Fraction(x)) for x in legs], "lengths": [_rat(Fraction(x)) for x in lengths], "corrected": [_rat(Fraction(x)) for x in corrected]}


def contour_certificate(*, z1, z2, fraction, height) -> dict:
    """A ``contour`` certificate (m, m, no unit, m)."""
    return {"kind": "contour", "z1": _rat(Fraction(z1)), "z2": _rat(Fraction(z2)), "fraction": _rat(Fraction(fraction)), "height": _rat(Fraction(height))}
