"""Producers of the certificates of the materials field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _parameters,
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "crack_certificate",
    "fatigue_certificate",
    "thermal_shock_certificate",
]


def crack_certificate(*, shape, stress, size, toughness) -> dict:
    """A ``crack`` certificate (-, MPa, m, MPa √m)."""
    return {"kind": "crack", "shape": _rat(Fraction(shape)), "stress": _rat(Fraction(stress)), "size": _rat(Fraction(size)), "toughness": _rat(Fraction(toughness))}


def thermal_shock_certificate(*, modulus, expansion, poisson, jump, strength) -> dict:
    """A ``thermal-shock`` certificate (Pa, 1/K, no unit, K, Pa)."""
    return {"kind": "thermal-shock", "modulus": _rat(Fraction(modulus)), "expansion": _rat(Fraction(expansion)), "poisson": _rat(Fraction(poisson)), "jump": _rat(Fraction(jump)), "strength": _rat(Fraction(strength))}


def fatigue_certificate(history, *, constant, slope: int, limit, tests, conditions=None) -> dict:
    """A ``fatigue`` certificate. ``history`` is a list of ``(stress range, cycles)``; the life
    at the stress range ``S`` is ``constant / S**slope``. Each test gives at least ``stress``.
    The checker refuses a stress outside the tests."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "fatigue", "constant": q(constant), "slope": slope, "limit": q(limit),
            "history": [{"stress": q(s), "cycles": q(n)} for s, n in history],
            "tests": [_parameters(t) for t in tests], "conditions": _parameters(conditions or {})}
