"""Producers of vehicle certificates: electric range (``ev-range``), cornering
(``cornering``) and power at the wheels (``road-power``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "ev_range_certificate",
    "cornering_certificate",
    "road_power_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def ev_range_certificate(*, energy, rolling, drag, speed, min_range) -> dict:
    """An ``ev-range`` certificate: J at the wheels, N, kg/m, m/s, m."""
    return {"kind": "ev-range", "energy": _q(energy), "rolling": _q(rolling), "drag": _q(drag),
            "speed": _q(speed), "minRange": _q(min_range)}


def cornering_certificate(*, grip, gravity, radius, speed, track, centre_height) -> dict:
    """A ``cornering`` certificate: no unit, m/s², m, m/s, m, m."""
    return {"kind": "cornering", "grip": _q(grip), "gravity": _q(gravity),
            "radius": _q(radius), "speed": _q(speed), "track": _q(track),
            "centreHeight": _q(centre_height)}


def road_power_certificate(*, rolling, mass, gravity, drag, speed, power) -> dict:
    """A ``road-power`` certificate: no unit, kg, m/s², kg/m, m/s, W."""
    return {"kind": "road-power", "rolling": _q(rolling), "mass": _q(mass),
            "gravity": _q(gravity), "drag": _q(drag), "speed": _q(speed), "power": _q(power)}
