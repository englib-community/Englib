"""Producers of ship certificates: trim (``trim-change``), hull girder strength
(``hull-girder``) and voyage fuel (``voyage-fuel``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "trim_change_certificate",
    "hull_girder_certificate",
    "voyage_fuel_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def trim_change_certificate(*, weights, levers, mct, max_change) -> dict:
    """A ``trim-change`` certificate: weights (t, negative when removed), levers (m from the
    centre of flotation, positive forward), MCT (t·m/cm), largest change (cm)."""
    return {"kind": "trim-change", "weights": [_q(w) for w in weights],
            "levers": [_q(d) for d in levers], "mct": _q(mct), "maxChange": _q(max_change)}


def hull_girder_certificate(*, cases, section_modulus, allowed_stress) -> dict:
    """A ``hull-girder`` certificate: ``cases`` is a list of ``(still_water, wave)`` moments
    (N·m); section modulus (m³); allowed stress (Pa), both from the class rules."""
    return {"kind": "hull-girder",
            "cases": [{"stillWater": _q(s), "wave": _q(w)} for s, w in cases],
            "sectionModulus": _q(section_modulus), "allowedStress": _q(allowed_stress)}


def voyage_fuel_certificate(*, coefficient, speed, distance, fuel) -> dict:
    """A ``voyage-fuel`` certificate: t/h/kn³, kn, nmi, t."""
    return {"kind": "voyage-fuel", "coefficient": _q(coefficient), "speed": _q(speed),
            "distance": _q(distance), "fuel": _q(fuel)}
