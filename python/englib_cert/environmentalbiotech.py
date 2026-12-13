"""Producers of the certificates of the environmentalbiotech field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "biogas_certificate",
    "compost_certificate",
    "remediation_certificate",
]


def remediation_certificate(*, start, target, rate, time) -> dict:
    """A ``remediation`` certificate (mg/kg, mg/kg, 1/day, days)."""
    return {"kind": "remediation", "start": _rat(Fraction(start)), "target": _rat(Fraction(target)), "rate": _rat(Fraction(rate)), "time": _rat(Fraction(time))}


def compost_certificate(*, mass, carbon, nitrogen, low, high) -> dict:
    """A ``compost`` certificate (kg, fractions, ratios)."""
    return {"kind": "compost", "mass": [_rat(Fraction(x)) for x in mass], "carbon": [_rat(Fraction(x)) for x in carbon], "nitrogen": [_rat(Fraction(x)) for x in nitrogen], "low": _rat(Fraction(low)), "high": _rat(Fraction(high))}


def biogas_certificate(*, solids, methane_yield, heating_value, energy) -> dict:
    """A ``biogas`` certificate (kg, m³/kg, MJ/m³, MJ)."""
    return {"kind": "biogas", "solids": _rat(Fraction(solids)), "methaneYield": _rat(Fraction(methane_yield)), "heatingValue": _rat(Fraction(heating_value)), "energy": _rat(Fraction(energy))}
