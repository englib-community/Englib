"""Producers of industrial biotechnology certificates: enzyme stability (``enzyme-activity``),
yield (``yield-balance``), diafiltration (``diafiltration``) and column capacity
(``column-capacity``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "enzyme_activity_certificate",
    "yield_balance_certificate",
    "diafiltration_certificate",
    "column_capacity_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def enzyme_activity_certificate(*, initial, rate, time, min_activity) -> dict:
    """An ``enzyme-activity`` certificate: activity units, 1/h, h."""
    return {"kind": "enzyme-activity", "initial": _q(initial), "rate": _q(rate), "time": _q(time),
            "minActivity": _q(min_activity)}


def yield_balance_certificate(*, initial_biomass, yield_, substrate, target) -> dict:
    """A ``yield-balance`` certificate: g/L, g/g."""
    return {"kind": "yield-balance", "initialBiomass": _q(initial_biomass), "yield": _q(yield_),
            "substrate": _q(substrate), "target": _q(target)}


def diafiltration_certificate(*, initial, diavolumes, sieving, max_left) -> dict:
    """A ``diafiltration`` certificate: concentrations, diavolumes, a sieving coefficient."""
    return {"kind": "diafiltration", "initial": _q(initial), "diavolumes": _q(diavolumes),
            "sieving": _q(sieving), "maxLeft": _q(max_left)}


def column_capacity_certificate(*, fraction, capacity, volume, product) -> dict:
    """A ``column-capacity`` certificate: a fraction, g/L, L, g."""
    return {"kind": "column-capacity", "fraction": _q(fraction), "capacity": _q(capacity),
            "volume": _q(volume), "product": _q(product)}
