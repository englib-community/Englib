"""Producers of geomatic certificates: Mercator scale (``mercator-scale``), levelling
corrections (``curvature-correction``), the horizon
(``horizon-range``) and photo overlap (``photo-overlap``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "mercator_scale_certificate",
    "curvature_correction_certificate",
    "horizon_range_certificate",
    "photo_overlap_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def mercator_scale_certificate(*, latitude, max_scale) -> dict:
    """A ``mercator-scale`` certificate: the latitude in radians."""
    return {"kind": "mercator-scale", "latitude": _q(latitude), "maxScale": _q(max_scale)}


def curvature_correction_certificate(*, refraction, distance, radius, max_correction) -> dict:
    """A ``curvature-correction`` certificate: a coefficient, m."""
    return {"kind": "curvature-correction", "refraction": _q(refraction),
            "distance": _q(distance), "radius": _q(radius), "maxCorrection": _q(max_correction)}


def horizon_range_certificate(*, radius, height, distance) -> dict:
    """A ``horizon-range`` certificate: m."""
    return {"kind": "horizon-range", "radius": _q(radius), "height": _q(height),
            "distance": _q(distance)}


def photo_overlap_certificate(*, base, side, height, focal, min_overlap) -> dict:
    """A ``photo-overlap`` certificate: m, mm, a share."""
    return {"kind": "photo-overlap", "base": _q(base), "side": _q(side), "height": _q(height),
            "focal": _q(focal), "minOverlap": _q(min_overlap)}
