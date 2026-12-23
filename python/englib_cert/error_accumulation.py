"""Producer of ``error-accumulation`` certificates: an error carried from step to step of a
repeated computation (amplified by at most ``L``, increased by at most ``δ`` per step) stays within
a bound. The checker's bound is computed here as in ``Englib.Core.Accumulation`` (``accumUp``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import fraction_text
from .float_error_bound import _round_up, _up

__all__ = ["error_accumulation_bound", "error_accumulation_certificate"]


def error_accumulation_bound(amplification, per_step, initial=0, steps=None):
    """The checker's bound (``accumUp``) as a ``Fraction``, or ``None`` (``L ≥ 1`` without
    ``steps``, or a negative input)."""
    L, d, e = Fraction(amplification), Fraction(per_step), Fraction(initial)
    if L < 0 or d < 0 or e < 0:
        return None
    if steps is None:
        return max(e, d / (1 - L)) if L < 1 else None
    m = e
    for _ in range(steps):
        e = _up(L * e + d)
        m = max(m, e)
    return m


def error_accumulation_certificate(amplification, per_step, *, initial=0, steps=None,
                                   bound=None, digits=3) -> dict:
    """An ``error-accumulation`` certificate. Without ``bound``, the checker's bound rounded up
    to ``digits`` significant digits."""
    if bound is None:
        b = error_accumulation_bound(amplification, per_step, initial, steps)
        if b is None:
            raise ValueError("no bound: the amplification is at least 1; give steps")
        bound = _round_up(b, digits) if b > 0 else b
    c = {"kind": "error-accumulation",
         "amplification": fraction_text(Fraction(amplification)),
         "perStep": fraction_text(Fraction(per_step))}
    if Fraction(initial) != 0:
        c["initial"] = fraction_text(Fraction(initial))
    if steps is not None:
        c["steps"] = steps
    c["bound"] = fraction_text(Fraction(bound))
    return c
