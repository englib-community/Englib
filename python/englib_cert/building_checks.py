"""Producers of building certificates: ventilation flow (``ventilation-flow``) and egress width
(``egress-width``). The rates and widths required come from the code that applies."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "ventilation_flow_certificate",
    "egress_width_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def ventilation_flow_certificate(*, air_changes, volume, per_person, people, flow) -> dict:
    """A ``ventilation-flow`` certificate: 1/h, m³, m³/h per person, persons, m³/h."""
    return {"kind": "ventilation-flow", "airChanges": _q(air_changes), "volume": _q(volume),
            "perPerson": _q(per_person), "people": _q(people), "flow": _q(flow)}


def egress_width_certificate(*, width, per_person, occupants) -> dict:
    """An ``egress-width`` certificate: widths in one unit, persons."""
    return {"kind": "egress-width", "width": _q(width), "perPerson": _q(per_person),
            "occupants": _q(occupants)}
