"""Producers of the certificates of the otherengineering field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "conveyor_certificate",
    "irrigation_certificate",
    "sprayer_certificate",
]


def irrigation_certificate(*, kc, et0, rain, efficiency, applied) -> dict:
    """A ``irrigation`` certificate (-, mm, mm, 0 to 1, mm)."""
    return {"kind": "irrigation", "kc": _rat(Fraction(kc)), "et0": _rat(Fraction(et0)), "rain": _rat(Fraction(rain)), "efficiency": _rat(Fraction(efficiency)), "applied": _rat(Fraction(applied))}


def conveyor_certificate(*, density, area, speed, demand) -> dict:
    """A ``conveyor`` certificate (kg/m³, m², m/s, kg/s)."""
    return {"kind": "conveyor", "density": _rat(Fraction(density)), "area": _rat(Fraction(area)), "speed": _rat(Fraction(speed)), "demand": _rat(Fraction(demand))}


def sprayer_certificate(*, flow, speed, width, max_rate) -> dict:
    """A ``sprayer`` certificate (m³/s, m/s, m, m³/m²)."""
    return {"kind": "sprayer", "flow": _rat(Fraction(flow)), "speed": _rat(Fraction(speed)), "width": _rat(Fraction(width)), "maxRate": _rat(Fraction(max_rate))}
