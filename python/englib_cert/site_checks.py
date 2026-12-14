"""Producers of building certificates: luminaire counts (``lighting-count``), crew durations
(``crew-duration``) and earned value forecasts (``earned-value``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "lighting_count_certificate",
    "crew_duration_certificate",
    "earned_value_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def lighting_count_certificate(*, luminaires, flux, utilisation, maintenance, area,
                               illuminance) -> dict:
    """A ``lighting-count`` certificate: luminaires, lm, fractions, m², lux."""
    return {"kind": "lighting-count", "luminaires": int(luminaires), "flux": _q(flux),
            "utilisation": _q(utilisation), "maintenance": _q(maintenance), "area": _q(area),
            "illuminance": _q(illuminance)}


def crew_duration_certificate(*, quantity, crews, productivity, max_days) -> dict:
    """A ``crew-duration`` certificate: work, crews, work per day, days."""
    return {"kind": "crew-duration", "quantity": _q(quantity), "crews": _q(crews),
            "productivity": _q(productivity), "maxDays": _q(max_days)}


def earned_value_certificate(*, budget, earned, actual, cap) -> dict:
    """An ``earned-value`` certificate: amounts in one currency."""
    return {"kind": "earned-value", "budget": _q(budget), "earned": _q(earned),
            "actual": _q(actual), "cap": _q(cap)}
