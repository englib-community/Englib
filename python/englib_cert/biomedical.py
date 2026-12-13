"""Producers of the certificates of the biomedical field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "dosing_certificate",
    "ramp_certificate",
    "scaffold_certificate",
]


def ramp_certificate(*, rise, run, max_slope) -> dict:
    """A ``ramp`` certificate (m, m, rise over run)."""
    return {"kind": "ramp", "rise": _rat(Fraction(rise)), "run": _rat(Fraction(run)), "maxSlope": _rat(Fraction(max_slope))}


def scaffold_certificate(*, surface, consumption, diffusivity, thickness) -> dict:
    """A ``scaffold`` certificate (mol/m³, mol/(m³·s), m²/s, m)."""
    return {"kind": "scaffold", "surface": _rat(Fraction(surface)), "consumption": _rat(Fraction(consumption)), "diffusivity": _rat(Fraction(diffusivity)), "thickness": _rat(Fraction(thickness))}


def dosing_certificate(*, dose, keep_low, keep_high, after: int, low, high) -> dict:
    """A ``dosing`` certificate. A model only, not medical advice."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "dosing", "dose": q(dose), "keepLow": q(keep_low), "keepHigh": q(keep_high),
            "after": after, "low": q(low), "high": q(high)}
