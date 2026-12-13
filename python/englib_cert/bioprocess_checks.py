"""Producers of environmental biotechnology certificates: treatment lagoon (``lagoon-outflow``),
detection limit (``detection-limit``) and light at depth (``light-depth``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "lagoon_outflow_certificate",
    "detection_limit_certificate",
    "light_depth_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def lagoon_outflow_certificate(*, inflow, rate, detention, target) -> dict:
    """A ``lagoon-outflow`` certificate: mg/L, 1/d, d, mg/L."""
    return {"kind": "lagoon-outflow", "inflow": _q(inflow), "rate": _q(rate),
            "detention": _q(detention), "target": _q(target)}


def detection_limit_certificate(*, blank, slope, sigma, factor, concentration) -> dict:
    """A ``detection-limit`` certificate; the factor comes from the method that applies."""
    return {"kind": "detection-limit", "blank": _q(blank), "slope": _q(slope), "sigma": _q(sigma),
            "factor": _q(factor), "concentration": _q(concentration)}


def light_depth_certificate(*, surface, attenuation, depth, min_light) -> dict:
    """A ``light-depth`` certificate: light, 1/m, m, light."""
    return {"kind": "light-depth", "surface": _q(surface), "attenuation": _q(attenuation),
            "depth": _q(depth), "minLight": _q(min_light)}
