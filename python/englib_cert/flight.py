"""Producers of flight performance certificates: aircraft range (``breguet-range``), orbit
transfer (``orbit-transfer``) and stagnation temperature (``stagnation-temperature``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "breguet_range_certificate",
    "orbit_transfer_certificate",
    "stagnation_temperature_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def breguet_range_certificate(*, speed, fuel_consumption, lift_to_drag, start_weight,
                              end_weight, min_range) -> dict:
    """A ``breguet-range`` certificate: the aircraft flies at least ``min_range`` (m) in cruise
    at ``speed`` (m/s), with the thrust specific ``fuel_consumption`` (1/s), the
    ``lift_to_drag`` ratio, from ``start_weight`` to ``end_weight`` (one unit)."""
    return {"kind": "breguet-range", "speed": _q(speed), "fuelConsumption": _q(fuel_consumption),
            "liftToDrag": _q(lift_to_drag), "startWeight": _q(start_weight),
            "endWeight": _q(end_weight), "minRange": _q(min_range)}


def orbit_transfer_certificate(*, mu, r1, r2, budget) -> dict:
    """An ``orbit-transfer`` certificate: the two-burn (Hohmann) transfer from the round orbit
    ``r1`` to ``r2`` (m, from the planet's centre, ``r1 < r2``) around a planet of gravity
    parameter ``mu`` (m³/s²) needs at most ``budget`` (m/s)."""
    return {"kind": "orbit-transfer", "mu": _q(mu), "r1": _q(r1), "r2": _q(r2),
            "budget": _q(budget)}


def stagnation_temperature_certificate(*, air_temperature, gamma, mach,
                                       max_temperature) -> dict:
    """A ``stagnation-temperature`` certificate: the air stopped on the nose stays at or below
    ``max_temperature`` (K) up to ``mach``, in air at ``air_temperature`` (K) with the ratio of
    heat capacities ``gamma``."""
    return {"kind": "stagnation-temperature", "airTemperature": _q(air_temperature),
            "gamma": _q(gamma), "mach": _q(mach), "maxTemperature": _q(max_temperature)}
