"""Producers of geomatic certificates: trilateration (``trilateration``), receiver clock bias
(``clock-bias``), map area (``map-area``) and slope distance reduction (``slope-reduction``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "trilateration_certificate",
    "clock_bias_certificate",
    "map_area_certificate",
    "slope_reduction_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def trilateration_certificate(*, a_east, a_north, b_east, b_north, c_east, c_north, d_a, d_b, d_c,
                              x, y) -> dict:
    """A ``trilateration`` certificate: coordinates in one unit, squared distances."""
    return {"kind": "trilateration", "aEast": _q(a_east), "aNorth": _q(a_north),
            "bEast": _q(b_east), "bNorth": _q(b_north), "cEast": _q(c_east),
            "cNorth": _q(c_north), "dA": _q(d_a), "dB": _q(d_b), "dC": _q(d_c), "x": _q(x),
            "y": _q(y)}


def clock_bias_certificate(*, pseudorange, distance, light_speed, max_bias) -> dict:
    """A ``clock-bias`` certificate: m, m, m/s, s."""
    return {"kind": "clock-bias", "pseudorange": _q(pseudorange), "distance": _q(distance),
            "lightSpeed": _q(light_speed), "maxBias": _q(max_bias)}


def map_area_certificate(*, scale, map_length, map_width, min_area, max_area) -> dict:
    """A ``map-area`` certificate: scale denominator, map lengths, ground areas."""
    return {"kind": "map-area", "scale": _q(scale), "mapLength": _q(map_length),
            "mapWidth": _q(map_width), "minArea": _q(min_area), "maxArea": _q(max_area)}


def slope_reduction_certificate(*, slope, height, low, high) -> dict:
    """A ``slope-reduction`` certificate: lengths in one unit."""
    return {"kind": "slope-reduction", "slope": _q(slope), "height": _q(height), "low": _q(low),
            "high": _q(high)}
