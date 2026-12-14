"""Producers of maritime certificates: wave speed (``wave-speed``), diving depth (``dive-depth``),
fuel range (``fuel-range``) and mooring wind loads (``mooring-wind``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "wave_speed_certificate",
    "dive_depth_certificate",
    "fuel_range_certificate",
    "mooring_wind_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def wave_speed_certificate(*, gravity, wave_number, low, high) -> dict:
    """A ``wave-speed`` certificate: m/s², rad/m, m/s."""
    return {"kind": "wave-speed", "gravity": _q(gravity), "waveNumber": _q(wave_number),
            "low": _q(low), "high": _q(high)}


def dive_depth_certificate(*, density, gravity, depth, allowable) -> dict:
    """A ``dive-depth`` certificate: kg/m³, m/s², m, Pa."""
    return {"kind": "dive-depth", "density": _q(density), "gravity": _q(gravity),
            "depth": _q(depth), "allowable": _q(allowable)}


def fuel_range_certificate(*, speed, fuel, consumption, min_range) -> dict:
    """A ``fuel-range`` certificate: kn, t, t/h, nmi."""
    return {"kind": "fuel-range", "speed": _q(speed), "fuel": _q(fuel),
            "consumption": _q(consumption), "minRange": _q(min_range)}


def mooring_wind_certificate(*, coefficient, density, area, wind, capacity) -> dict:
    """A ``mooring-wind`` certificate: kg/m³, m², m/s, N."""
    return {"kind": "mooring-wind", "coefficient": _q(coefficient), "density": _q(density),
            "area": _q(area), "wind": _q(wind), "capacity": _q(capacity)}
