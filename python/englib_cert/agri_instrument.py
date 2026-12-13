"""Producers of certificates for drying (``drying-water``), Wheatstone bridges
(``wheatstone-bridge``) and silos (``silo-pressure``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "drying_water_certificate",
    "wheatstone_bridge_certificate",
    "silo_pressure_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def drying_water_certificate(*, mass, moisture_in, moisture_out, max_water) -> dict:
    """A ``drying-water`` certificate: kg, wet-basis fractions, kg."""
    return {"kind": "drying-water", "mass": _q(mass), "moistureIn": _q(moisture_in),
            "moistureOut": _q(moisture_out), "maxWater": _q(max_water)}


def wheatstone_bridge_certificate(*, supply, r1, r2, r3, r4, min_output, max_output) -> dict:
    """A ``wheatstone-bridge`` certificate: V, ohm, V."""
    return {"kind": "wheatstone-bridge", "supply": _q(supply), "r1": _q(r1), "r2": _q(r2),
            "r3": _q(r3), "r4": _q(r4), "minOutput": _q(min_output), "maxOutput": _q(max_output)}


def silo_pressure_certificate(*, weight, friction, depth, max_pressure) -> dict:
    """A ``silo-pressure`` certificate: N/m³, 1/m, m, Pa."""
    return {"kind": "silo-pressure", "weight": _q(weight), "friction": _q(friction),
            "depth": _q(depth), "maxPressure": _q(max_pressure)}
