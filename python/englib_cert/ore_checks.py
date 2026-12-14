"""Producers of mineral resources certificates: cut-off grades (``cutoff-grade``) and oxide
reduction temperatures (``oxide-reduction``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "cutoff_grade_certificate",
    "oxide_reduction_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def cutoff_grade_certificate(*, cost, price, recovery, grade) -> dict:
    """A ``cutoff-grade`` certificate: currency per tonne of rock, currency per tonne of metal,
    fractions."""
    return {"kind": "cutoff-grade", "cost": _q(cost), "price": _q(price),
            "recovery": _q(recovery), "grade": _q(grade)}


def oxide_reduction_certificate(*, enthalpy, entropy, temperature) -> dict:
    """An ``oxide-reduction`` certificate: J/mol, J/(mol·K), K."""
    return {"kind": "oxide-reduction", "enthalpy": _q(enthalpy), "entropy": _q(entropy),
            "temperature": _q(temperature)}
