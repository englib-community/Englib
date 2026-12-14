"""Producers of other engineering certificates: field capacity (``field-capacity``), strain gauges
(``strain-gauge``), resistance thermometers (``rtd-temperature``), chutes (``chute-slide``) and
drawbar power (``drawbar-power``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "field_capacity_certificate",
    "strain_gauge_certificate",
    "rtd_temperature_certificate",
    "chute_slide_certificate",
    "drawbar_power_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def field_capacity_certificate(*, width, speed, efficiency, min_rate) -> dict:
    """A ``field-capacity`` certificate: m, m/h, a share, m²/h."""
    return {"kind": "field-capacity", "width": _q(width), "speed": _q(speed),
            "efficiency": _q(efficiency), "minRate": _q(min_rate)}


def strain_gauge_certificate(*, gauge_factor, resistance, change, strain) -> dict:
    """A ``strain-gauge`` certificate: Ω and a strain."""
    return {"kind": "strain-gauge", "gaugeFactor": _q(gauge_factor), "resistance": _q(resistance),
            "change": _q(change), "strain": _q(strain)}


def rtd_temperature_certificate(*, reference, coefficient, resistance, min_temperature) -> dict:
    """An ``rtd-temperature`` certificate: Ω, 1/K, K."""
    return {"kind": "rtd-temperature", "reference": _q(reference), "coefficient": _q(coefficient),
            "resistance": _q(resistance), "minTemperature": _q(min_temperature)}


def chute_slide_certificate(*, gravity, sine, cosine, friction, min_accel) -> dict:
    """A ``chute-slide`` certificate: m/s² and ratios."""
    return {"kind": "chute-slide", "gravity": _q(gravity), "sine": _q(sine), "cosine": _q(cosine),
            "friction": _q(friction), "minAccel": _q(min_accel)}


def drawbar_power_certificate(*, force, speed, efficiency, power) -> dict:
    """A ``drawbar-power`` certificate: N, m/s, a share, W."""
    return {"kind": "drawbar-power", "force": _q(force), "speed": _q(speed),
            "efficiency": _q(efficiency), "power": _q(power)}
