"""Producers of the certificates of the aerospace field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "stall_certificate",
    "torsion_box_certificate",
    "weight_balance_certificate",
]


def weight_balance_certificate(*, mass, arm, forward, aft, max_mass) -> dict:
    """A ``weight-balance`` certificate (kg, m, m, m, kg)."""
    return {"kind": "weight-balance", "mass": [_rat(Fraction(x)) for x in mass], "arm": [_rat(Fraction(x)) for x in arm], "forward": _rat(Fraction(forward)), "aft": _rat(Fraction(aft)), "maxMass": _rat(Fraction(max_mass))}


def torsion_box_certificate(*, torque, area, thickness, allowable) -> dict:
    """A ``torsion-box`` certificate (N·m, m², m, Pa)."""
    return {"kind": "torsion-box", "torque": _rat(Fraction(torque)), "area": _rat(Fraction(area)), "thickness": _rat(Fraction(thickness)), "allowable": _rat(Fraction(allowable))}


def stall_certificate(*, weight, density, area, lift_coefficient, speed) -> dict:
    """A ``stall`` certificate (N, kg/m³, m², no unit, m/s)."""
    return {"kind": "stall", "weight": _rat(Fraction(weight)), "density": _rat(Fraction(density)), "area": _rat(Fraction(area)), "liftCoefficient": _rat(Fraction(lift_coefficient)), "speed": _rat(Fraction(speed))}
