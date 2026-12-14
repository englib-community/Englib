"""Producers of aerospace certificates: level turns (``turn-radius``), rocket thrust
(``rocket-thrust``), eclipse batteries (``eclipse-battery``) and light ties (``light-tie``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "turn_radius_certificate",
    "rocket_thrust_certificate",
    "eclipse_battery_certificate",
    "light_tie_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def turn_radius_certificate(*, speed, gravity, load_factor, max_radius) -> dict:
    """A ``turn-radius`` certificate: m/s, m/s², a load factor, m."""
    return {"kind": "turn-radius", "speed": _q(speed), "gravity": _q(gravity),
            "loadFactor": _q(load_factor), "maxRadius": _q(max_radius)}


def rocket_thrust_certificate(*, mass_flow, exhaust_speed, exit_pressure, ambient_pressure,
                              exit_area, min_thrust) -> dict:
    """A ``rocket-thrust`` certificate: kg/s, m/s, Pa, Pa, m², N."""
    return {"kind": "rocket-thrust", "massFlow": _q(mass_flow), "exhaustSpeed": _q(exhaust_speed),
            "exitPressure": _q(exit_pressure), "ambientPressure": _q(ambient_pressure),
            "exitArea": _q(exit_area), "minThrust": _q(min_thrust)}


def eclipse_battery_certificate(*, power, eclipse, depth, efficiency, capacity) -> dict:
    """An ``eclipse-battery`` certificate: W, h, fractions, Wh."""
    return {"kind": "eclipse-battery", "power": _q(power), "eclipse": _q(eclipse),
            "depth": _q(depth), "efficiency": _q(efficiency), "capacity": _q(capacity)}


def light_tie_certificate(*, density, strength, length, force, max_mass) -> dict:
    """A ``light-tie`` certificate: kg/m³, Pa, m, N, kg."""
    return {"kind": "light-tie", "density": _q(density), "strength": _q(strength),
            "length": _q(length), "force": _q(force), "maxMass": _q(max_mass)}
