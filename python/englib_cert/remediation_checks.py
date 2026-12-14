"""Producers of environmental biotechnology certificates: wetlands (``wetland-outflow``),
biosorption (``langmuir-uptake``), sterile insects (``sterile-release``) and biofilters
(``biofilter-load``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "wetland_outflow_certificate",
    "langmuir_uptake_certificate",
    "sterile_release_certificate",
    "biofilter_load_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def wetland_outflow_certificate(*, inflow, rate, area, flow, max_outflow) -> dict:
    """A ``wetland-outflow`` certificate: mg/L, m/day, m², m³/day."""
    return {"kind": "wetland-outflow", "inflow": _q(inflow), "rate": _q(rate), "area": _q(area),
            "flow": _q(flow), "maxOutflow": _q(max_outflow)}


def langmuir_uptake_certificate(*, capacity, affinity, concentration, min_uptake) -> dict:
    """A ``langmuir-uptake`` certificate: mg/g, L/mg, mg/L, mg/g."""
    return {"kind": "langmuir-uptake", "capacity": _q(capacity), "affinity": _q(affinity),
            "concentration": _q(concentration), "minUptake": _q(min_uptake)}


def sterile_release_certificate(*, wild, sterile, max_fertile) -> dict:
    """A ``sterile-release`` certificate: counts and a share."""
    return {"kind": "sterile-release", "wild": _q(wild), "sterile": _q(sterile),
            "maxFertile": _q(max_fertile)}


def biofilter_load_certificate(*, bed, flow, inlet, min_residence, max_loading) -> dict:
    """A ``biofilter-load`` certificate: m³, m³/s, g/m³, s, g/(m³·s)."""
    return {"kind": "biofilter-load", "bed": _q(bed), "flow": _q(flow), "inlet": _q(inlet),
            "minResidence": _q(min_residence), "maxLoading": _q(max_loading)}
