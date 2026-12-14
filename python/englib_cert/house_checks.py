"""Producers of building certificates: rainwater (``rain-harvest``), hot water (``hot-water``),
solar gain (``solar-gain``) and cost indices (``cost-index``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "rain_harvest_certificate",
    "hot_water_certificate",
    "solar_gain_certificate",
    "cost_index_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def rain_harvest_certificate(*, coefficient, area, rainfall, demand) -> dict:
    """A ``rain-harvest`` certificate: a coefficient, m², m, m³."""
    return {"kind": "rain-harvest", "coefficient": _q(coefficient), "area": _q(area),
            "rainfall": _q(rainfall), "demand": _q(demand)}


def hot_water_certificate(*, mass, heat, rise, efficiency, max_energy) -> dict:
    """A ``hot-water`` certificate: kg, J/(kg·K), K, an efficiency, J."""
    return {"kind": "hot-water", "mass": _q(mass), "heat": _q(heat), "rise": _q(rise),
            "efficiency": _q(efficiency), "maxEnergy": _q(max_energy)}


def solar_gain_certificate(*, shading, transmittance, area, irradiance, max_gain) -> dict:
    """A ``solar-gain`` certificate: factors, m², W/m², W."""
    return {"kind": "solar-gain", "shading": _q(shading), "transmittance": _q(transmittance),
            "area": _q(area), "irradiance": _q(irradiance), "maxGain": _q(max_gain)}


def cost_index_certificate(*, cost, index_from, index_to, budget) -> dict:
    """A ``cost-index`` certificate: a cost, two index values, a budget."""
    return {"kind": "cost-index", "cost": _q(cost), "indexFrom": _q(index_from),
            "indexTo": _q(index_to), "budget": _q(budget)}
