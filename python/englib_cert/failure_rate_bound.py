"""Producer of ``failure-rate-bound`` certificates: an upper bound on a constant failure rate
from ``k`` failures in an exposure ``T`` (the Poisson model; a lower bound on the MTBF)."""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import fraction_text

__all__ = ["poisson_cdf", "failure_rate_bound", "failure_rate_bound_certificate"]

# Relative margin above the exact tail when searching for the least bound: the checker bounds
# e^(-m) above with a relative error of about 1e-15 and this search uses floating point.
_MARGIN = 1e-9


def poisson_cdf(failures: int, mean) -> float:
    """``P(N ≤ failures)`` for a Poisson count of mean ``mean`` (floating point)."""
    m = float(mean)
    term, total = 1.0, 1.0
    for i in range(1, failures + 1):
        term *= m / i
        total += term
    return math.exp(-m) * total


def failure_rate_bound(exposure, failures: int, risk, step=Fraction(1, 10000)) -> Fraction:
    """The least rate ``m / exposure``, ``m`` a multiple of ``step``, with
    ``P(N ≤ failures) ≤ risk`` (with a small margin): an upper confidence bound at level
    ``1 − risk``. Rounding the mean up to the grid keeps it valid."""
    exposure, risk, step = Fraction(exposure), Fraction(risk), Fraction(step)
    ok = lambda j: poisson_cdf(failures, j * step) * (1 + _MARGIN) <= float(risk)
    hi = 1
    while not ok(hi):
        hi *= 2
    lo = 0
    while lo < hi:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo * step / exposure


def failure_rate_bound_certificate(*, exposure, failures: int, risk, bound=None) -> dict:
    """A ``failure-rate-bound`` certificate: ``failures`` failures in ``exposure`` (hours,
    kilometres, demands) show that a constant failure rate is at most ``bound`` per unit of
    exposure, at confidence ``1 − risk``. Without ``bound``, the least one found by
    ``failure_rate_bound``."""
    if bound is None:
        bound = failure_rate_bound(exposure, failures, risk)
    return {"kind": "failure-rate-bound", "exposure": fraction_text(Fraction(exposure)),
            "failures": failures, "bound": fraction_text(Fraction(bound)),
            "risk": fraction_text(Fraction(risk))}
