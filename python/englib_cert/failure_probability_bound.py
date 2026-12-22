"""Producer of ``failure-probability-bound`` certificates: an upper bound on a failure
probability from ``n`` independent trials with ``k`` failures (one-sided Clopper–Pearson)."""

from __future__ import annotations

from fractions import Fraction
from math import comb

from ._common import fraction_text

__all__ = ["binomial_cdf", "failure_probability_bound", "failure_probability_bound_certificate"]


def binomial_cdf(trials: int, failures: int, p) -> Fraction:
    """``P(X ≤ failures)`` for ``X ~ Bin(trials, p)``, exactly."""
    p = Fraction(p)
    return sum((comb(trials, i) * p ** i * (1 - p) ** (trials - i)
                for i in range(failures + 1)), Fraction(0))


def failure_probability_bound(trials: int, failures: int, risk, step=Fraction(1, 10000)) -> Fraction:
    """The least multiple of ``step`` that is an upper confidence bound at level ``1 − risk``: the
    least ``p`` on that grid with ``P(X ≤ failures) ≤ risk``. Rounding the exact Clopper–Pearson
    bound up to the grid keeps it valid (``P(X ≤ k)`` decreases as ``p`` grows)."""
    risk, step = Fraction(risk), Fraction(step)
    lo, hi = 0, int(1 / step)  # binary search over the grid; at p = 1 the tail is 0 if k < n
    if binomial_cdf(trials, failures, hi * step) > risk:
        raise ValueError("no bound below 1: every failure probability fits the data")
    while lo < hi:
        mid = (lo + hi) // 2
        if binomial_cdf(trials, failures, mid * step) <= risk:
            hi = mid
        else:
            lo = mid + 1
    return lo * step


def failure_probability_bound_certificate(*, trials: int, failures: int, risk, bound=None) -> dict:
    """A ``failure-probability-bound`` certificate: ``failures`` failures in ``trials`` independent
    trials show that the failure probability is at most ``bound`` at confidence ``1 − risk``.
    Without ``bound``, the least one on a grid of ``1/10000`` (``failure_probability_bound``)."""
    if bound is None:
        bound = failure_probability_bound(trials, failures, risk)
    return {"kind": "failure-probability-bound", "trials": trials, "failures": failures,
            "bound": fraction_text(Fraction(bound)), "risk": fraction_text(Fraction(risk))}
