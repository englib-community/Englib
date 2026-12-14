"""Producers of aircraft and spaceflight certificates: glide reach (``glide-reach``), true airspeed
(``true-airspeed``), rocket speed gain (``rocket-delta-v``) and escape speed (``escape-speed``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "glide_reach_certificate",
    "true_airspeed_certificate",
    "rocket_delta_v_certificate",
    "escape_speed_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def glide_reach_certificate(*, height, glide_ratio, distance) -> dict:
    """A ``glide-reach`` certificate: height and distance in one unit, glide ratio."""
    return {"kind": "glide-reach", "height": _q(height), "glideRatio": _q(glide_ratio),
            "distance": _q(distance)}


def true_airspeed_certificate(*, eas, sea_level_density, density, max_true) -> dict:
    """A ``true-airspeed`` certificate: speeds in one unit, densities in one unit."""
    return {"kind": "true-airspeed", "eas": _q(eas), "seaLevelDensity": _q(sea_level_density),
            "density": _q(density), "maxTrue": _q(max_true)}


def rocket_delta_v_certificate(*, exhaust_speed, initial_mass, final_mass, delta_v) -> dict:
    """A ``rocket-delta-v`` certificate: speeds in one unit, masses in one unit."""
    return {"kind": "rocket-delta-v", "exhaustSpeed": _q(exhaust_speed),
            "initialMass": _q(initial_mass), "finalMass": _q(final_mass), "deltaV": _q(delta_v)}


def escape_speed_certificate(*, mu, radius, speed) -> dict:
    """An ``escape-speed`` certificate: m³/s², m, m/s."""
    return {"kind": "escape-speed", "mu": _q(mu), "radius": _q(radius), "speed": _q(speed)}
