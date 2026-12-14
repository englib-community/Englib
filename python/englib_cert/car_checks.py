"""Producers of vehicle certificates: tractive force (``tractive-force``), speedometer error
(``speedometer-error``), engine efficiency (``engine-efficiency``) and the mass of a stiff tie
(``stiff-tie-mass``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "tractive_force_certificate",
    "speedometer_error_certificate",
    "engine_efficiency_certificate",
    "stiff_tie_mass_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def tractive_force_certificate(*, torque, ratio, efficiency, wheel_radius, min_force) -> dict:
    """A ``tractive-force`` certificate: N·m, ratio, efficiency, m, N."""
    return {"kind": "tractive-force", "torque": _q(torque), "ratio": _q(ratio),
            "efficiency": _q(efficiency), "wheelRadius": _q(wheel_radius),
            "minForce": _q(min_force)}


def speedometer_error_certificate(*, shown, original_diameter, fitted_diameter, max_true) -> dict:
    """A ``speedometer-error`` certificate: speeds in one unit, diameters in one unit."""
    return {"kind": "speedometer-error", "shown": _q(shown),
            "originalDiameter": _q(original_diameter), "fittedDiameter": _q(fitted_diameter),
            "maxTrue": _q(max_true)}


def engine_efficiency_certificate(*, consumption, heating_value, min_efficiency) -> dict:
    """An ``engine-efficiency`` certificate: g/kWh, MJ/kg, a fraction."""
    return {"kind": "engine-efficiency", "consumption": _q(consumption),
            "heatingValue": _q(heating_value), "minEfficiency": _q(min_efficiency)}


def stiff_tie_mass_certificate(*, density, modulus, stiffness, length, max_mass) -> dict:
    """A ``stiff-tie-mass`` certificate: kg/m³, Pa, N/m, m, kg."""
    return {"kind": "stiff-tie-mass", "density": _q(density), "modulus": _q(modulus),
            "stiffness": _q(stiffness), "length": _q(length), "maxMass": _q(max_mass)}
