"""Producers of compliance certificates with transcribed regulations: ambient air quality
(``air-quality``), drinking water (``drinking-water``) and occupational noise (``noise-dose``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "air_quality_certificate",
    "drinking_water_certificate",
    "noise_dose_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def air_quality_certificate(*, jurisdiction, law, pollutant, period, values) -> dict:
    """An ``air-quality`` certificate: the averages of one pollutant over one period (``"hour"``,
    ``"day"`` or ``"year"``) for a calendar year, µg/m³."""
    return {"kind": "air-quality", "jurisdiction": jurisdiction, "law": law,
            "pollutant": pollutant, "period": period, "values": [_q(v) for v in values]}


def drinking_water_certificate(*, jurisdiction, law, date, ex_works, measured) -> dict:
    """A ``drinking-water`` certificate: ``date`` as ``yyyymmdd``, ``measured`` a mapping from
    parameter names to concentrations in mg/L."""
    return {"kind": "drinking-water", "jurisdiction": jurisdiction, "law": law, "date": int(date),
            "exWorks": bool(ex_works),
            "measured": [{"parameter": p, "value": _q(v)} for p, v in measured.items()]}


def noise_dose_certificate(*, country, law, periods) -> dict:
    """A ``noise-dose`` certificate: ``periods`` a list of (level in dBA, hours)."""
    return {"kind": "noise-dose", "country": country, "law": law,
            "periods": [{"level": _q(lv), "hours": _q(h)} for lv, h in periods]}
