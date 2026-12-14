"""Producers of materials certificates: lattice matching (``lattice-match``), wood shrinkage
(``wood-shrinkage``), stretchable conductors (``stretch-resistance``) and piezoelectric stacks
(``piezo-stroke``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "lattice_match_certificate",
    "wood_shrinkage_certificate",
    "stretch_resistance_certificate",
    "piezo_stroke_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def lattice_match_certificate(*, lattice_a, lattice_b, composition, substrate, tolerance) -> dict:
    """A ``lattice-match`` certificate: lattice constants in one unit, a fraction."""
    return {"kind": "lattice-match", "latticeA": _q(lattice_a), "latticeB": _q(lattice_b),
            "composition": _q(composition), "substrate": _q(substrate), "tolerance": _q(tolerance)}


def wood_shrinkage_certificate(*, size, total_shrinkage, fibre_saturation, moisture_from,
                               moisture_to, max_shrinkage) -> dict:
    """A ``wood-shrinkage`` certificate: lengths in one unit, fractions."""
    return {"kind": "wood-shrinkage", "size": _q(size), "totalShrinkage": _q(total_shrinkage),
            "fibreSaturation": _q(fibre_saturation), "moistureFrom": _q(moisture_from),
            "moistureTo": _q(moisture_to), "maxShrinkage": _q(max_shrinkage)}


def stretch_resistance_certificate(*, resistance, stretch, max_resistance) -> dict:
    """A ``stretch-resistance`` certificate: ohm, a ratio, ohm."""
    return {"kind": "stretch-resistance", "resistance": _q(resistance), "stretch": _q(stretch),
            "maxResistance": _q(max_resistance)}


def piezo_stroke_certificate(*, layers, coefficient, voltage, min_stroke) -> dict:
    """A ``piezo-stroke`` certificate: layers, m/V, V, m."""
    return {"kind": "piezo-stroke", "layers": int(layers), "coefficient": _q(coefficient),
            "voltage": _q(voltage), "minStroke": _q(min_stroke)}
