"""Producers of the certificates of the environmental field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "hazard_certificate",
    "recycling_certificate",
    "runoff_certificate",
]


def hazard_certificate(*, conc, rfd, intake, frequency, duration, body_weight, averaging) -> dict:
    """A ``hazard`` certificate (consistent units, see the format guide)."""
    return {"kind": "hazard", "conc": [_rat(Fraction(x)) for x in conc], "rfd": [_rat(Fraction(x)) for x in rfd], "intake": _rat(Fraction(intake)), "frequency": _rat(Fraction(frequency)), "duration": _rat(Fraction(duration)), "bodyWeight": _rat(Fraction(body_weight)), "averaging": _rat(Fraction(averaging))}


def runoff_certificate(*, coefficient, area, limit) -> dict:
    """A ``runoff`` certificate (no unit, m², no unit)."""
    return {"kind": "runoff", "coefficient": [_rat(Fraction(x)) for x in coefficient], "area": [_rat(Fraction(x)) for x in area], "limit": _rat(Fraction(limit))}


def recycling_certificate(*, recycled, generated, target) -> dict:
    """A ``recycling`` certificate (t, t, fraction)."""
    return {"kind": "recycling", "recycled": [_rat(Fraction(x)) for x in recycled], "generated": [_rat(Fraction(x)) for x in generated], "target": _rat(Fraction(target))}
