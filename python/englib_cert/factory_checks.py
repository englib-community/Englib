"""Producers of manufacturing certificates: casting risers (``casting-riser``), order costs
(``order-cost``), OEE (``equipment-effectiveness``) and box stacks (``box-stack``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "casting_riser_certificate",
    "order_cost_certificate",
    "equipment_effectiveness_certificate",
    "box_stack_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def casting_riser_certificate(*, casting_volume, casting_area, riser_volume, riser_area,
                              factor) -> dict:
    """A ``casting-riser`` certificate: volumes and areas in one length unit, a factor."""
    return {"kind": "casting-riser", "castingVolume": _q(casting_volume),
            "castingArea": _q(casting_area), "riserVolume": _q(riser_volume),
            "riserArea": _q(riser_area), "factor": _q(factor)}


def order_cost_certificate(*, demand, order_cost, holding_cost, quantity, max_cost) -> dict:
    """An ``order-cost`` certificate: units per year, currency, units, currency per year."""
    return {"kind": "order-cost", "demand": _q(demand), "orderCost": _q(order_cost),
            "holdingCost": _q(holding_cost), "quantity": _q(quantity), "maxCost": _q(max_cost)}


def equipment_effectiveness_certificate(*, availability, performance, quality, min_oee) -> dict:
    """An ``equipment-effectiveness`` certificate: fractions."""
    return {"kind": "equipment-effectiveness", "availability": _q(availability),
            "performance": _q(performance), "quality": _q(quality), "minOee": _q(min_oee)}


def box_stack_certificate(*, boxes, weight, strength, safety) -> dict:
    """A ``box-stack`` certificate: boxes, N, N, a factor."""
    return {"kind": "box-stack", "boxes": int(boxes), "weight": _q(weight),
            "strength": _q(strength), "safety": _q(safety)}
