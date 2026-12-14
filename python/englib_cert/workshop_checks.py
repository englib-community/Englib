"""Producers of manufacturing certificates: print time (``build-time``), cutting cost
(``machining-cost``), lithography (``lithography-resolution``) and measuring temperature
(``gauge-temperature``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "build_time_certificate",
    "machining_cost_certificate",
    "lithography_resolution_certificate",
    "gauge_temperature_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def build_time_certificate(*, height, layer, time_per_layer, max_time) -> dict:
    """A ``build-time`` certificate: mm, one time unit."""
    return {"kind": "build-time", "height": _q(height), "layer": _q(layer),
            "timePerLayer": _q(time_per_layer), "maxTime": _q(max_time)}


def machining_cost_certificate(*, time_cost, tool_cost, exponent, speed, max_cost) -> dict:
    """A ``machining-cost`` certificate: coefficients, an exponent, a speed, a cost."""
    return {"kind": "machining-cost", "timeCost": _q(time_cost), "toolCost": _q(tool_cost),
            "exponent": int(exponent), "speed": _q(speed), "maxCost": _q(max_cost)}


def lithography_resolution_certificate(*, k1, k2, wavelength, aperture, feature,
                                       min_focus) -> dict:
    """A ``lithography-resolution`` certificate: factors, nm, an aperture."""
    return {"kind": "lithography-resolution", "k1": _q(k1), "k2": _q(k2),
            "wavelength": _q(wavelength), "aperture": _q(aperture), "feature": _q(feature),
            "minFocus": _q(min_focus)}


def gauge_temperature_certificate(*, length, part_expansion, scale_expansion, offset,
                                  tolerance) -> dict:
    """A ``gauge-temperature`` certificate: mm, 1/K, K, mm."""
    return {"kind": "gauge-temperature", "length": _q(length),
            "partExpansion": _q(part_expansion), "scaleExpansion": _q(scale_expansion),
            "offset": _q(offset), "tolerance": _q(tolerance)}
