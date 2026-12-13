"""Producers of chemical process certificates: adiabatic flame temperature
(``flame-temperature``), reactor conversion (``reactor-conversion``) and packed bed pressure
drop (``packed-bed``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "flame_temperature_certificate",
    "reactor_conversion_certificate",
    "packed_bed_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def flame_temperature_certificate(*, fuel, air_ratio, nitrogen_per_oxygen, inlet_temperature,
                                  low, high) -> dict:
    """A ``flame-temperature`` certificate: ``fuel`` (``"CH4"``, ``"H2"`` or ``"CO"``) burnt
    completely with ``air_ratio`` times the air it needs (air of O₂ and N₂, with
    ``nitrogen_per_oxygen`` moles of N₂ per mole of O₂), coming in at ``inlet_temperature``
    (K), has its adiabatic flame temperature between ``low`` and ``high`` (K)."""
    return {"kind": "flame-temperature", "fuel": fuel, "airRatio": _q(air_ratio),
            "nitrogenPerOxygen": _q(nitrogen_per_oxygen),
            "inletTemperature": _q(inlet_temperature), "low": _q(low), "high": _q(high)}


def reactor_conversion_certificate(*, reactor, rate_constant, residence_time, min_conversion,
                                   tanks=1) -> dict:
    """A ``reactor-conversion`` certificate: ``reactor`` is ``"tanks"`` (``tanks`` equal
    stirred tanks in a row) or ``"plug"`` (a tube); a first order reaction with
    ``rate_constant`` (1/s) and the total ``residence_time`` (s) converts at least
    ``min_conversion`` (a fraction)."""
    cert = {"kind": "reactor-conversion", "reactor": reactor, "rateConstant": _q(rate_constant),
            "residenceTime": _q(residence_time), "minConversion": _q(min_conversion)}
    if reactor == "tanks":
        cert["tanks"] = int(tanks)
    return cert


def packed_bed_certificate(*, viscosity, density, void_fraction, particle_diameter, speed,
                           length, max_pressure_drop) -> dict:
    """A ``packed-bed`` certificate (Ergun): Pa·s, kg/m³, no unit, m, m/s (superficial), m,
    Pa."""
    return {"kind": "packed-bed", "viscosity": _q(viscosity), "density": _q(density),
            "voidFraction": _q(void_fraction), "particleDiameter": _q(particle_diameter),
            "speed": _q(speed), "length": _q(length), "maxPressureDrop": _q(max_pressure_drop)}
