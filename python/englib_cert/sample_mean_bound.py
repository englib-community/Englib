"""Producer of ``sample-mean-bound`` certificates: a bound on the mean of a quantity with known
limits, from independent samples (Hoeffding)."""

from __future__ import annotations

from fractions import Fraction
from math import log, sqrt

from ._common import fraction_text

#: Grid of the checker (``gridSteps``), its greatest exponent and its number of series terms.
_GRID = 2 ** 32
_EXPONENT_CAP = 64
_TERMS = 300

__all__ = ["sample_mean_bound_certificate"]


def _shows(values: list[Fraction], low: Fraction, high: Fraction, bound: Fraction,
           risk: Fraction) -> bool:
    """``Hoeffding.shows`` of the checker: whether ``values`` show that the mean is below
    ``bound``."""
    width, n = high - low, len(values)
    places = sum(-((low - v) * _GRID // width) for v in values)
    gap = bound - (low + width * places / (_GRID * n))
    if gap <= 0:
        return False
    exponent = min(Fraction(2 * n * (gap / width) ** 2 * _GRID // 1, _GRID),
                   Fraction(_EXPONENT_CAP))
    term, total = Fraction(1), Fraction(0)
    for k in range(_TERMS):
        total += term
        if total >= 1 / risk:
            return True
        term = term * exponent / (k + 1)
    return False


def sample_mean_bound_certificate(*, samples, low, high, risk, side: str = "upper",
                                  bound=None) -> dict:
    """A ``sample-mean-bound`` certificate: the mean of a quantity between ``low`` and ``high``
    is at most (``side="upper"``) or at least (``side="lower"``) ``bound`` at confidence
    ``1 − risk``. Without ``bound``, the closest one to the average, on a grid of
    ``(high − low) / 10000``, that the samples show."""
    values = [Fraction(str(v)) for v in samples]
    low, high, risk = Fraction(str(low)), Fraction(str(high)), Fraction(str(risk))
    if side not in ("upper", "lower"):
        raise ValueError('side: "upper" or "lower"')
    if not values or not low < high or not 0 < risk < 1:
        raise ValueError("needs samples, low < high and 0 < risk < 1")
    if not all(low <= v <= high for v in values):
        raise ValueError("a sample is outside [low, high]")
    if bound is None:
        sign = 1 if side == "upper" else -1
        mirrored = [sign * v for v in values]
        a, b = sorted((sign * low, sign * high))
        width = b - a
        step = width / 10000
        start = sum(mirrored) / len(values) + width * Fraction(
            sqrt(log(1 / float(risk)) / (2 * len(values))))
        point = a + step * ((start - a) // step)
        while not _shows(mirrored, a, b, point, risk):
            if point > b + width:
                raise ValueError("these samples show no bound at this risk: take more samples")
            point += step
        bound = sign * point
    else:
        bound = Fraction(str(bound))
    return {"kind": "sample-mean-bound", "low": fraction_text(low), "high": fraction_text(high),
            "side": side, "bound": fraction_text(bound), "risk": fraction_text(risk),
            "samples": [fraction_text(v) for v in values]}
