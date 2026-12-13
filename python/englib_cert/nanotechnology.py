"""Producers of the certificates of the nanotechnology field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "ald_certificate",
    "bragg_certificate",
    "landauer_certificate",
]


def ald_certificate(*, target, growth, cycles) -> dict:
    """A ``ald`` certificate (nm, nm per cycle, cycles)."""
    return {"kind": "ald", "target": _rat(Fraction(target)), "growth": _rat(Fraction(growth)), "cycles": int(cycles)}


def bragg_certificate(*, wavelength, index, thickness) -> dict:
    """A ``bragg`` certificate (nm, no unit, nm)."""
    return {"kind": "bragg", "wavelength": _rat(Fraction(wavelength)), "index": [_rat(Fraction(x)) for x in index], "thickness": [_rat(Fraction(x)) for x in thickness]}


def landauer_certificate(*, quantum, transmission, required) -> dict:
    """A ``landauer`` certificate (S, no unit, S)."""
    return {"kind": "landauer", "quantum": _rat(Fraction(quantum)), "transmission": [_rat(Fraction(x)) for x in transmission], "required": _rat(Fraction(required))}
