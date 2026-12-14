"""Producers of nanotechnology certificates: crystallite size (``crystal-size``), confinement gap
(``box-gap``), specific surface (``specific-surface``) and tunnel current (``tunnel-current``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "crystal_size_certificate",
    "box_gap_certificate",
    "specific_surface_certificate",
    "tunnel_current_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def crystal_size_certificate(*, shape_factor, wavelength, width, cos_theta, max_size) -> dict:
    """A ``crystal-size`` certificate: nm, radians, a cosine, nm."""
    return {"kind": "crystal-size", "shapeFactor": _q(shape_factor), "wavelength": _q(wavelength),
            "width": _q(width), "cosTheta": _q(cos_theta), "maxSize": _q(max_size)}


def box_gap_certificate(*, constant, size, level, min_gap) -> dict:
    """A ``box-gap`` certificate: energy times length squared, length, a level, energy."""
    return {"kind": "box-gap", "constant": _q(constant), "size": _q(size), "level": int(level),
            "minGap": _q(min_gap)}


def specific_surface_certificate(*, density, radius, min_surface) -> dict:
    """A ``specific-surface`` certificate: kg/m³, m, m²/kg."""
    return {"kind": "specific-surface", "density": _q(density), "radius": _q(radius),
            "minSurface": _q(min_surface)}


def tunnel_current_certificate(*, prefactor, decay, gap, max_current) -> dict:
    """A ``tunnel-current`` certificate: current, 1/nm, nm, current."""
    return {"kind": "tunnel-current", "prefactor": _q(prefactor), "decay": _q(decay),
            "gap": _q(gap), "maxCurrent": _q(max_current)}
