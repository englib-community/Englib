"""Producers of environmental certificates: urban air (``box-model``), lakes (``lake-balance``),
compost blends (``carbon-nitrogen``) and cancer risk (``cancer-risk``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "box_model_certificate",
    "lake_balance_certificate",
    "carbon_nitrogen_certificate",
    "cancer_risk_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def box_model_certificate(*, background, flux, length, wind, mixing_height,
                          max_concentration) -> dict:
    """A ``box-model`` certificate: concentrations, flux per area, m, m/s, m."""
    return {"kind": "box-model", "background": _q(background), "flux": _q(flux),
            "length": _q(length), "wind": _q(wind), "mixingHeight": _q(mixing_height),
            "maxConcentration": _q(max_concentration)}


def lake_balance_certificate(*, load, outflow, decay, volume, max_concentration) -> dict:
    """A ``lake-balance`` certificate: g/day, m³/day, 1/day, m³, g/m³."""
    return {"kind": "lake-balance", "load": _q(load), "outflow": _q(outflow), "decay": _q(decay),
            "volume": _q(volume), "maxConcentration": _q(max_concentration)}


def carbon_nitrogen_certificate(*, mass1, carbon1, nitrogen1, mass2, carbon2, nitrogen2, low,
                                high) -> dict:
    """A ``carbon-nitrogen`` certificate: masses, contents as fractions, ratios."""
    return {"kind": "carbon-nitrogen", "mass1": _q(mass1), "carbon1": _q(carbon1),
            "nitrogen1": _q(nitrogen1), "mass2": _q(mass2), "carbon2": _q(carbon2),
            "nitrogen2": _q(nitrogen2), "low": _q(low), "high": _q(high)}


def cancer_risk_certificate(*, slope_factor, concentration, intake_rate, frequency, duration,
                            body_weight, averaging, max_risk) -> dict:
    """A ``cancer-risk`` certificate: exposure values and a slope factor."""
    return {"kind": "cancer-risk", "slopeFactor": _q(slope_factor),
            "concentration": _q(concentration), "intakeRate": _q(intake_rate),
            "frequency": _q(frequency), "duration": _q(duration), "bodyWeight": _q(body_weight),
            "averaging": _q(averaging), "maxRisk": _q(max_risk)}
