"""Combining the peaks of modal responses (SRSS, CQC), and the ``modal-combination``
certificate.

The combined value ``√(Σ rᵢ²)`` (SRSS) or ``√(Σᵢ Σⱼ ρᵢⱼ rᵢ rⱼ)`` (CQC, with Der Kiureghian's
1981 correlation for one damping ratio) is irrational in general, so the certificate claims an
interval around it: the value computed here, widened by a relative margin. The Lean checker
brackets each ``ρᵢⱼ`` exactly and proves that the value lies in the interval
(``Englib.Core.Modes.Combination``).
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Mapping, Sequence

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "cqc",
    "modal_combination_certificate",
    "srss",
]

#: Relative width added on each side of the computed value (the checker's own rounding of
#: ``ρ`` is about 1e-12, far below).
DEFAULT_MARGIN = 1e-6
#: Significant digits of the claimed bounds.
BOUND_DIGITS = 9


def rho(damping: float, beta: float) -> float:
    """Der Kiureghian's correlation of two modes with damping ratio ``damping`` and ratio of
    frequencies ``beta``."""
    z = damping
    return (8 * z * z * (1 + beta) * beta ** 1.5
            / ((1 - beta * beta) ** 2 + 4 * z * z * beta * (1 + beta) ** 2))


def srss(peaks: Sequence[float]) -> float:
    """Square root of the sum of squares."""
    return math.sqrt(sum(float(r) ** 2 for r in peaks))


def cqc(peaks: Sequence[float], frequencies: Sequence[float], damping: float) -> float:
    """Complete quadratic combination."""
    r = [float(x) for x in peaks]
    w = [float(x) for x in frequencies]
    s = sum(rho(float(damping), w[j] / w[i]) * r[i] * r[j]
            for i in range(len(r)) for j in range(len(r)))
    return math.sqrt(max(s, 0.0))


def _round(x: float, up: bool) -> Fraction:
    if x == 0:
        return Fraction(0)
    e = math.floor(math.log10(abs(x))) - BOUND_DIGITS + 1
    scale = Fraction(10) ** e
    q = Fraction(x) / scale
    n = math.ceil(q) if up else math.floor(q)
    return n * scale


def modal_combination_certificate(responses: Mapping[str, Sequence], rule: str = "cqc",
                                  frequencies: Sequence = (), damping=None,
                                  margin: float = DEFAULT_MARGIN) -> dict:
    """A ``modal-combination`` certificate: for each named quantity, its peaks per mode (with
    their signs) and bounds of the combined value."""
    if rule not in ("srss", "cqc"):
        raise ValueError("rule must be 'srss' or 'cqc'")
    out = []
    for name, peaks in responses.items():
        v = cqc(peaks, frequencies, damping) if rule == "cqc" else srss(peaks)
        out.append({"name": name, "peaks": [_rat(Fraction(str(p)) if isinstance(p, float)
                                                 else Fraction(p)) for p in peaks],
                    "upper": _rat(_round(v * (1 + margin), True)),
                    "lower": _rat(max(Fraction(0), _round(v * (1 - margin), False)))})
    cert = {"kind": "modal-combination", "rule": rule, "responses": out}
    if rule == "cqc":
        cert["damping"] = _rat(Fraction(str(damping)) if isinstance(damping, float)
                               else Fraction(damping))
        cert["frequencies"] = [_rat(Fraction(str(f)) if isinstance(f, float) else Fraction(f))
                               for f in frequencies]
    return cert
