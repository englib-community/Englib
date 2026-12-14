"""Producers of wind power certificates: the Betz limit (``betz-limit``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "betz_limit_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def betz_limit_certificate(*, density, area, wind, power) -> dict:
    """A ``betz-limit`` certificate: kg/m³, m², m/s, W."""
    return {"kind": "betz-limit", "density": _q(density), "area": _q(area), "wind": _q(wind),
            "power": _q(power)}
