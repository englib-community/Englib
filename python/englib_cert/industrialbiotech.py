"""Producers of the certificates of the industrialbiotech field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "aeration_certificate",
    "pcr_certificate",
    "sterilization_certificate",
]


def aeration_certificate(*, kla, saturation, uptake, minimum) -> dict:
    """A ``aeration`` certificate (1/h, mg/L, mg/(L h), mg/L)."""
    return {"kind": "aeration", "kla": _rat(Fraction(kla)), "saturation": _rat(Fraction(saturation)), "uptake": _rat(Fraction(uptake)), "minimum": _rat(Fraction(minimum))}


def pcr_certificate(*, initial, efficiency, cycles, target) -> dict:
    """A ``pcr`` certificate (copies, fraction, cycles, copies)."""
    return {"kind": "pcr", "initial": _rat(Fraction(initial)), "efficiency": _rat(Fraction(efficiency)), "cycles": int(cycles), "target": _rat(Fraction(target))}


def sterilization_certificate(*, initial, reductions, target) -> dict:
    """A ``sterilization`` certificate (number, count, number)."""
    return {"kind": "sterilization", "initial": _rat(Fraction(initial)), "reductions": int(reductions), "target": _rat(Fraction(target))}
