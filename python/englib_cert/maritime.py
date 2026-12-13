"""Producers of the certificates of the maritime field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "deadweight_certificate",
    "draught_certificate",
    "floating_certificate",
]


def draught_certificate(*, draught, density, lowest_density, max_draught) -> dict:
    """A ``draught`` certificate (m, kg/m³, kg/m³, m)."""
    return {"kind": "draught", "draught": _rat(Fraction(draught)), "density": _rat(Fraction(density)), "lowestDensity": _rat(Fraction(lowest_density)), "maxDraught": _rat(Fraction(max_draught))}


def deadweight_certificate(*, displacement, lightship, consumables, cargo) -> dict:
    """A ``deadweight`` certificate (t)."""
    return {"kind": "deadweight", "displacement": _rat(Fraction(displacement)), "lightship": _rat(Fraction(lightship)), "consumables": _rat(Fraction(consumables)), "cargo": _rat(Fraction(cargo))}


def floating_certificate(*, length, breadth, deck, mass, centre, water, tilt, margin) -> dict:
    """A ``floating`` certificate for a box-shaped barge, in consistent units; ``tilt`` is the
    tangent of the largest tilt."""
    data = {"length": length, "breadth": breadth, "deck": deck, "mass": mass, "centre": centre,
            "water": water, "tilt": tilt, "margin": margin}
    return {"kind": "floating", **{k: _rat(Fraction(x)) for k, x in data.items()}}
