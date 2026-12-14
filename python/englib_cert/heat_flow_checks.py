"""Producers of fluid and heat certificates: radiation loss (``radiation-loss``), drag power
(``drag-power``), settling tanks (``settling-capture``) and reverse osmosis
(``reverse-osmosis``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "radiation_loss_certificate",
    "drag_power_certificate",
    "settling_capture_certificate",
    "reverse_osmosis_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def radiation_loss_certificate(*, emissivity, area, surface, surroundings, max_loss) -> dict:
    """A ``radiation-loss`` certificate: m², K, K, W."""
    return {"kind": "radiation-loss", "emissivity": _q(emissivity), "area": _q(area),
            "surface": _q(surface), "surroundings": _q(surroundings), "maxLoss": _q(max_loss)}


def drag_power_certificate(*, density, drag_coefficient, area, speed, max_power) -> dict:
    """A ``drag-power`` certificate: kg/m³, m², m/s, W."""
    return {"kind": "drag-power", "density": _q(density), "dragCoefficient": _q(drag_coefficient),
            "area": _q(area), "speed": _q(speed), "maxPower": _q(max_power)}


def settling_capture_certificate(*, extra_density, gravity, viscosity, diameter, depth, length,
                                 flow_speed) -> dict:
    """A ``settling-capture`` certificate: SI units."""
    return {"kind": "settling-capture", "extraDensity": _q(extra_density), "gravity": _q(gravity),
            "viscosity": _q(viscosity), "diameter": _q(diameter), "depth": _q(depth),
            "length": _q(length), "flowSpeed": _q(flow_speed)}


def reverse_osmosis_certificate(*, permeability, pressure, vant_hoff, concentration, gas_constant,
                                temperature, min_flux) -> dict:
    """A ``reverse-osmosis`` certificate: SI units."""
    return {"kind": "reverse-osmosis", "permeability": _q(permeability), "pressure": _q(pressure),
            "vantHoff": _q(vant_hoff), "concentration": _q(concentration),
            "gasConstant": _q(gas_constant), "temperature": _q(temperature),
            "minFlux": _q(min_flux)}
