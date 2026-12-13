"""Producers of nanotechnology certificates: chip yield (``chip-yield``), cantilever frequency
(``cantilever-frequency``) and resonant mass sensor (``mass-sensor``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "chip_yield_certificate",
    "cantilever_frequency_certificate",
    "mass_sensor_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def chip_yield_certificate(*, density, area, min_yield) -> dict:
    """A ``chip-yield`` certificate: defects per cm², cm², a fraction."""
    return {"kind": "chip-yield", "density": _q(density), "area": _q(area),
            "minYield": _q(min_yield)}


def cantilever_frequency_certificate(*, modulus, density, mass_share, width, thickness, length,
                                     min_frequency) -> dict:
    """A ``cantilever-frequency`` certificate: Pa, kg/m³, no unit, m, m, m, Hz."""
    return {"kind": "cantilever-frequency", "modulus": _q(modulus), "density": _q(density),
            "massShare": _q(mass_share), "width": _q(width), "thickness": _q(thickness),
            "length": _q(length), "minFrequency": _q(min_frequency)}


def mass_sensor_certificate(*, stiffness, before, after, min_mass, max_mass) -> dict:
    """A ``mass-sensor`` certificate: N/m, Hz, Hz, kg, kg."""
    return {"kind": "mass-sensor", "stiffness": _q(stiffness), "before": _q(before),
            "after": _q(after), "minMass": _q(min_mass), "maxMass": _q(max_mass)}
