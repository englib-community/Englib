"""Producers of materials certificates: space-charge-limited current (``space-charge``), elastic
strain (``elastic-strain``), carrier density (``carrier-density``) and Hall–Petch strength
(``hall-petch``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "space_charge_certificate",
    "elastic_strain_certificate",
    "carrier_density_certificate",
    "hall_petch_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def space_charge_certificate(*, permittivity, mobility, voltage, thickness, min_current) -> dict:
    """A ``space-charge`` certificate: F/m, m²/(V·s), V, m, A/m²."""
    return {"kind": "space-charge", "permittivity": _q(permittivity), "mobility": _q(mobility),
            "voltage": _q(voltage), "thickness": _q(thickness), "minCurrent": _q(min_current)}


def elastic_strain_certificate(*, modulus, poisson, stress1, stress2, stress3, max_strain) -> dict:
    """An ``elastic-strain`` certificate: one stress unit, strains."""
    return {"kind": "elastic-strain", "modulus": _q(modulus), "poisson": _q(poisson),
            "stress1": _q(stress1), "stress2": _q(stress2), "stress3": _q(stress3),
            "maxStrain": _q(max_strain)}


def carrier_density_certificate(*, doping, intrinsic, min_electrons) -> dict:
    """A ``carrier-density`` certificate: one density unit."""
    return {"kind": "carrier-density", "doping": _q(doping), "intrinsic": _q(intrinsic),
            "minElectrons": _q(min_electrons)}


def hall_petch_certificate(*, friction, coefficient, grain, min_yield) -> dict:
    """A ``hall-petch`` certificate: MPa, MPa·√m, m, MPa."""
    return {"kind": "hall-petch", "friction": _q(friction), "coefficient": _q(coefficient),
            "grain": _q(grain), "minYield": _q(min_yield)}
