"""Producers of industrial biotechnology certificates: Monod growth (``monod-growth``), binding
(``binding-fraction``), drug loading (``drug-loading``) and sustainable harvest
(``sustainable-harvest``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "monod_growth_certificate",
    "binding_fraction_certificate",
    "drug_loading_certificate",
    "sustainable_harvest_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def monod_growth_certificate(*, mu_max, half_saturation, substrate, min_rate) -> dict:
    """A ``monod-growth`` certificate: 1/h, concentrations in one unit, 1/h."""
    return {"kind": "monod-growth", "muMax": _q(mu_max), "halfSaturation": _q(half_saturation),
            "substrate": _q(substrate), "minRate": _q(min_rate)}


def binding_fraction_certificate(*, kd, concentration, min_bound) -> dict:
    """A ``binding-fraction`` certificate: concentrations in one unit, a fraction."""
    return {"kind": "binding-fraction", "kd": _q(kd), "concentration": _q(concentration),
            "minBound": _q(min_bound)}


def drug_loading_certificate(*, drug, carrier, min_content) -> dict:
    """A ``drug-loading`` certificate: masses in one unit, a fraction."""
    return {"kind": "drug-loading", "drug": _q(drug), "carrier": _q(carrier),
            "minContent": _q(min_content)}


def sustainable_harvest_certificate(*, rate, capacity, harvest) -> dict:
    """A ``sustainable-harvest`` certificate: 1/time, amount, amount per time."""
    return {"kind": "sustainable-harvest", "rate": _q(rate), "capacity": _q(capacity),
            "harvest": _q(harvest)}
