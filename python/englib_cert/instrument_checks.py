"""Producers of certificates for instruments and models: two-point calibration
(``calibration-line``), packing density (``packing-density``), instrument lag
(``instrument-lag``) and Froude scale models (``froude-model``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "calibration_line_certificate",
    "packing_density_certificate",
    "instrument_lag_certificate",
    "froude_model_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def calibration_line_certificate(*, raw1, value1, raw2, value2, raw_low, raw_high, low,
                                 high) -> dict:
    """A ``calibration-line`` certificate: raw readings and values."""
    return {"kind": "calibration-line", "raw1": _q(raw1), "value1": _q(value1), "raw2": _q(raw2),
            "value2": _q(value2), "rawLow": _q(raw_low), "rawHigh": _q(raw_high), "low": _q(low),
            "high": _q(high)}


def packing_density_certificate(*, solid_density, porosity, min_bulk, max_bulk,
                                max_void_ratio) -> dict:
    """A ``packing-density`` certificate: kg/m³, fractions."""
    return {"kind": "packing-density", "solidDensity": _q(solid_density),
            "porosity": _q(porosity), "minBulk": _q(min_bulk), "maxBulk": _q(max_bulk),
            "maxVoidRatio": _q(max_void_ratio)}


def instrument_lag_certificate(*, time_constant, initial_error, time, tolerance) -> dict:
    """An ``instrument-lag`` certificate: times in one unit, errors in the measured unit."""
    return {"kind": "instrument-lag", "timeConstant": _q(time_constant),
            "initialError": _q(initial_error), "time": _q(time), "tolerance": _q(tolerance)}


def froude_model_certificate(*, scale, full_speed, model_speed) -> dict:
    """A ``froude-model`` certificate: a length scale and two speeds."""
    return {"kind": "froude-model", "scale": _q(scale), "fullSpeed": _q(full_speed),
            "modelSpeed": _q(model_speed)}
