"""The ``mode-residuals`` certificate: natural frequencies enclosed from computed modes.

An eigenvalue solver returns mode shapes ``v`` and values ``μ = ω²`` with ``K v ≈ μ M v``. With
the residual ``r = K v − μ M v`` and lumped (diagonal) masses, some natural mode has
``(λ − μ)² vᵀ M v ≤ Σᵢ rᵢ² / mᵢ`` (Weinstein's bound, proved in
``Englib.Core.Modes.Residual``). The checker computes ``r`` exactly in one pass over the
stiffness, so its cost grows linearly with the model. It proves that some natural frequency
lies in each claimed range, not which one (``mode-frequencies`` proves the number).

The stiffness is given by its upper triangle (``upper_triplets``), as for ``explicit-step``.
"""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _rat

__all__ = ["mode_range", "mode_residuals_certificate", "residual_sums"]

#: The rational bounds on π the checker uses (``Englib.Modes.piLo``, ``Englib.Modes.piHi``):
#: π lies between them.
PI_LO = Fraction(3141592, 10**6)
PI_HI = Fraction(3141593, 10**6)
#: The range proposed for a mode is rounded outward to this many significant digits.
_DIGITS = 6


def residual_sums(mass, triplets, shape, value):
    """The two sums of the check, exactly: ``(Σ rᵢ² / mᵢ, Σ mᵢ vᵢ²)`` with
    ``r = K v − μ M v``."""
    rows, cols, values = triplets
    m = [Fraction(x) for x in mass]
    v = [Fraction(x) for x in shape]
    mu = Fraction(value)
    y = [Fraction(0)] * len(m)
    for i, j, k in zip(rows, cols, values):
        k = Fraction(k)
        y[i] += k * v[j]
        if i != j:
            y[j] += k * v[i]
    s1 = sum(((yi - mu * mi * vi) ** 2 / mi for yi, mi, vi in zip(y, m, v)), Fraction(0))
    s2 = sum((mi * vi * vi for mi, vi in zip(m, v)), Fraction(0))
    return s1, s2


def _passes(s1, s2, mu, lo, hi):
    """The checker's test (``ModeResidual.nearOk``), with fractions."""
    a = (2 * PI_HI * lo) ** 2
    b = (2 * PI_LO * hi) ** 2
    return (s2 > 0 and 0 <= lo <= hi and a <= mu <= b and s1 <= (mu - a) ** 2 * s2
            and s1 <= (b - mu) ** 2 * s2)


def _round(x: float, up: bool, digits: int) -> Fraction:
    if x <= 0:
        return Fraction(0)
    q = Fraction(10) ** (digits - 1 - math.floor(math.log10(x)))
    return Fraction(math.ceil(Fraction(x) * q) if up else math.floor(Fraction(x) * q)) / q


def mode_range(mass, triplets, shape, value):
    """The narrowest range ``(lo, hi)`` in hertz, rounded outward, that the checker accepts for
    a computed mode (fractions). Raises ``ValueError`` if the residual is too large to enclose a
    frequency (``δ > μ``)."""
    s1, s2 = residual_sums(mass, triplets, shape, value)
    if s2 <= 0:
        raise ValueError("the shape is zero")
    mu = Fraction(value)
    delta = math.sqrt(s1 / s2)
    if delta >= mu:
        raise ValueError(f"the residual allows ω² within {delta:.3g} of {float(mu):.3g}: "
                         "no frequency range above 0 follows")
    for digits in range(_DIGITS, 0, -1):
        # a little outward, for the rounding of the floats and of π
        lo = _round(math.sqrt(float(mu) - delta) / (2 * float(PI_HI)) * (1 - 1e-9), False,
                    digits)
        hi = _round(math.sqrt(float(mu) + delta) / (2 * float(PI_LO)) * (1 + 1e-9), True,
                    digits)
        if _passes(s1, s2, mu, lo, hi):
            return lo, hi
    raise ValueError("no range found")


def _rayleigh(mass, triplets, shape):
    rows, cols, values = triplets
    num = 0.0
    for i, j, k in zip(rows, cols, values):
        t = k * shape[i] * shape[j]
        num += t if i == j else 2 * t
    den = sum(m * x * x for m, x in zip(mass, shape))
    return num / den


def mode_residuals_certificate(mass, triplets, modes, name=None):
    """A ``mode-residuals`` certificate for lumped masses ``mass``, the stiffness ``triplets``
    (``upper_triplets``) and computed ``modes``.

    Each mode is a shape (a list of floats), or a dict ``{"shape": v, "value": μ, "lo": a,
    "hi": b}`` where ``value`` (default: the Rayleigh quotient, a float) and the range in hertz
    (default: ``mode_range``) may be left out."""
    rows, cols, values = triplets
    out = []
    for d in modes:
        if not isinstance(d, dict):
            d = {"shape": d}
        shape = [float(x) for x in d["shape"]]
        mu = Fraction(d["value"]) if "value" in d else Fraction(_rayleigh(mass, triplets, shape))
        if "lo" in d and "hi" in d:
            lo, hi = Fraction(d["lo"]), Fraction(d["hi"])
        else:
            lo, hi = mode_range(mass, triplets, shape, mu)
        out.append({"shape": [_rat(Fraction(x)) for x in shape], "value": _rat(mu),
                    "lo": _rat(lo), "hi": _rat(hi)})
    cert = {"kind": "mode-residuals", "mass": [_rat(Fraction(m)) for m in mass],
            "stiffness": {"rows": list(rows), "cols": list(cols),
                          "values": [_rat(Fraction(v)) for v in values]},
            "modes": out}
    if name is not None:
        cert["name"] = name
    return cert
