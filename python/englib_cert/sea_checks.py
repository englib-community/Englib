"""Producers of maritime certificates: passage time (``passage-time``), submersible ballast
(``ballast-capacity``), hovercraft cushions (``hover-cushion``) and brake power
(``brake-power``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "passage_time_certificate",
    "ballast_capacity_certificate",
    "hover_cushion_certificate",
    "brake_power_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def passage_time_certificate(*, distance, speed, current, max_time) -> dict:
    """A ``passage-time`` certificate: nautical miles, knots, hours."""
    return {"kind": "passage-time", "distance": _q(distance), "speed": _q(speed),
            "current": _q(current), "maxTime": _q(max_time)}


def ballast_capacity_certificate(*, water_density, volume, mass, capacity) -> dict:
    """A ``ballast-capacity`` certificate: kg/m³, m³, kg, kg."""
    return {"kind": "ballast-capacity", "waterDensity": _q(water_density), "volume": _q(volume),
            "mass": _q(mass), "capacity": _q(capacity)}


def hover_cushion_certificate(*, weight, area, max_pressure) -> dict:
    """A ``hover-cushion`` certificate: N, m², Pa."""
    return {"kind": "hover-cushion", "weight": _q(weight), "area": _q(area),
            "maxPressure": _q(max_pressure)}


def brake_power_certificate(*, resistance, speed, hull, open_water, rotative, shaft,
                            installed) -> dict:
    """A ``brake-power`` certificate: kN, m/s, efficiencies, kW."""
    return {"kind": "brake-power", "resistance": _q(resistance), "speed": _q(speed),
            "hull": _q(hull), "openWater": _q(open_water), "rotative": _q(rotative),
            "shaft": _q(shaft), "installed": _q(installed)}
