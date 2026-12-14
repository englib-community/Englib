"""Producers of environmental certificates: CO₂ from fuel (``fuel-co2``), planet temperature
(``planet-temperature``), river oxygen sag (``oxygen-sag``) and the recycling cap
(``recycling-cap``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "fuel_co2_certificate",
    "planet_temperature_certificate",
    "oxygen_sag_certificate",
    "recycling_cap_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def fuel_co2_certificate(*, fuel, carbon_share, co2_molar, carbon_molar, cap) -> dict:
    """A ``fuel-co2`` certificate: masses in one unit, a fraction, g/mol."""
    return {"kind": "fuel-co2", "fuel": _q(fuel), "carbonShare": _q(carbon_share),
            "co2Molar": _q(co2_molar), "carbonMolar": _q(carbon_molar), "cap": _q(cap)}


def planet_temperature_certificate(*, solar, albedo, emissivity, sigma, max_temperature) -> dict:
    """A ``planet-temperature`` certificate: W/m², fractions, W/m²/K⁴, K."""
    return {"kind": "planet-temperature", "solar": _q(solar), "albedo": _q(albedo),
            "emissivity": _q(emissivity), "sigma": _q(sigma),
            "maxTemperature": _q(max_temperature)}


def oxygen_sag_certificate(*, deoxygenation, reaeration, demand, initial_deficit, time,
                           max_deficit) -> dict:
    """An ``oxygen-sag`` certificate: 1/d, mg/L, d."""
    return {"kind": "oxygen-sag", "deoxygenation": _q(deoxygenation),
            "reaeration": _q(reaeration), "demand": _q(demand),
            "initialDeficit": _q(initial_deficit), "time": _q(time), "maxDeficit": _q(max_deficit)}


def recycling_cap_certificate(*, virgin, recovered, max_total) -> dict:
    """A ``recycling-cap`` certificate: masses in one unit, a fraction."""
    return {"kind": "recycling-cap", "virgin": _q(virgin), "recovered": _q(recovered),
            "maxTotal": _q(max_total)}
