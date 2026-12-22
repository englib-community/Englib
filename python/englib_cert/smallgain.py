"""Robust stability of a loop: the ``dlti-small-gain`` certificate.

Two systems in a loop, each reading the other's outputs, cannot build up energy when the
product of their energy gains is below one (the small-gain theorem). Each gain is proved by a
``dlti-bounded-real`` certificate; the Lean checker checks both and that ``γ₁²γ₂² < 1``
(``Englib.Control.SmallGain``).
"""

from __future__ import annotations

from ._common import read_fraction
from .control import bounded_real_certificate

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "small_gain_certificate",
]


def small_gain_certificate(first, second, gamma1=None, gamma2=None) -> dict:
    """Build a ``dlti-small-gain`` certificate. ``first`` and ``second`` are ``(A, B, C, D)``
    of the two systems (the first with ``m`` inputs and ``p`` outputs, the second with ``p``
    inputs and ``m`` outputs); ``gamma1``, ``gamma2`` the gains to prove (default: estimates
    with a small margin). Raises ``ValueError`` when a gain cannot be proved or the loop gain
    is not below one."""
    c1 = bounded_real_certificate(*first, gamma=gamma1)
    c2 = bounded_real_certificate(*second, gamma=gamma2)
    g = lambda c: float(read_fraction(c["gamma2"]))
    if g(c1) * g(c2) >= 1:
        raise ValueError(f"the loop gain is not below one: γ₁²γ₂² ≈ {g(c1) * g(c2):.6g}")
    return {"kind": "dlti-small-gain", "first": c1, "second": c2}
