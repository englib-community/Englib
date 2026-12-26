"""Producer of ``failure-probability-bound`` certificates: an upper bound on a failure
probability from ``n`` independent trials with ``k`` failures (one-sided Clopper–Pearson)."""

from __future__ import annotations

from fractions import Fraction
from math import comb

from ._common import fraction_text

#: Up to this number of trials the checker computes the exact probability (``exactTrials``).
_EXACT_TRIALS = 2000

__all__ = ["binomial_cdf", "failure_probability_bound", "failure_probability_bound_certificate"]


def binomial_cdf(trials: int, failures: int, p) -> Fraction:
    """``P(X ≤ failures)`` for ``X ~ Bin(trials, p)``, exactly."""
    p = Fraction(p)
    return sum((comb(trials, i) * p ** i * (1 - p) ** (trials - i)
                for i in range(failures + 1)), Fraction(0))


def _cdf_up(n: int, k: int, p: Fraction) -> Fraction:
    """``binomCdfUp`` of the checker: an upper bound of ``binomial_cdf`` in integers, in about ``k``
    steps, for ``0 <= p < 1`` and ``k <= n``."""
    if not (0 <= p < 1 and k <= n):
        return binomial_cdf(n, k, p)
    a, d = p.numerator, p.denominator - p.numerator
    one = 2 ** (100 + min(16 * n, 3 * n * a // (2 * d)))

    def up(x, y):
        return -(-x // y)

    def power(x, f, m):
        if f == 0 or m == 0:
            return one
        h = power(x, f - 1, m // 2)
        s = up(h * h, one)
        return up(s * x, one) if m % 2 else s

    t = total = power(up(d * one, p.denominator), max(n.bit_length(), 1), n)
    for i in range(k):
        t = up(t * (n - i) * a, (i + 1) * d)
        total += t
    return Fraction(total, one)


def _tail(n: int, k: int, p: Fraction, fast: bool) -> Fraction:
    return _cdf_up(n, k, p) if fast and n > _EXACT_TRIALS else binomial_cdf(n, k, p)


def failure_probability_bound(trials: int, failures: int, risk, step=Fraction(1, 10000),
                              fast: bool = False) -> Fraction:
    """The least multiple of ``step`` that is an upper confidence bound at level ``1 − risk``: the
    least ``p`` on that grid with ``P(X ≤ failures) ≤ risk``. Rounding the exact Clopper–Pearson
    bound up to the grid keeps it valid (``P(X ≤ k)`` decreases as ``p`` grows). With ``fast``,
    samples above 2000 use the upper bound in integers of ``error-rate-bound`` and
    ``smoothing-radius``."""
    risk, step = Fraction(risk), Fraction(step)
    top = int(1 / step)
    if failures >= trials:          # below, at p = 1 the tail is 0
        raise ValueError("no bound below 1: every failure probability fits the data")
    lo, width = int(Fraction(failures, trials) / step), 1       # the bound is above the rate
    while lo + width < top and _tail(trials, failures, (lo + width) * step, fast) > risk:
        lo, width = lo + width, 2 * width
    hi = min(lo + width, top)       # then a binary search on the grid
    while lo < hi:
        mid = (lo + hi) // 2
        if _tail(trials, failures, mid * step, fast) <= risk:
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
