"""Producers of communications certificates: EIRP limit (``eirp-limit``), far field
(``far-field``), molecular message time (``diffusion-time``) and orbit period
(``orbit-period``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "eirp_limit_certificate",
    "far_field_certificate",
    "diffusion_time_certificate",
    "orbit_period_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def eirp_limit_certificate(*, power, gain, losses, limit) -> dict:
    """An ``eirp-limit`` certificate: dBW, dBi, dB, dBW."""
    return {"kind": "eirp-limit", "power": _q(power), "gain": _q(gain), "losses": _q(losses),
            "limit": _q(limit)}


def far_field_certificate(*, size, wavelength, distance) -> dict:
    """A ``far-field`` certificate: m."""
    return {"kind": "far-field", "size": _q(size), "wavelength": _q(wavelength),
            "distance": _q(distance)}


def diffusion_time_certificate(*, distance, diffusivity, max_time) -> dict:
    """A ``diffusion-time`` certificate: m, m²/s, s."""
    return {"kind": "diffusion-time", "distance": _q(distance), "diffusivity": _q(diffusivity),
            "maxTime": _q(max_time)}


def orbit_period_certificate(*, mu, radius, max_period) -> dict:
    """An ``orbit-period`` certificate: m³/s², m, s."""
    return {"kind": "orbit-period", "mu": _q(mu), "radius": _q(radius),
            "maxPeriod": _q(max_period)}
