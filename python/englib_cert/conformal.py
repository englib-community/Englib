"""Producers of statistical claims on test data: ``error-rate-bound`` (an upper confidence bound
of a model's error rate from a test set, one-sided Clopper–Pearson) and ``conformal-coverage``
(the threshold of split conformal prediction and its prediction sets, arXiv:2107.07511)."""

from __future__ import annotations

from fractions import Fraction
from math import ceil
from typing import Iterable, Sequence

from ._common import fraction_text
from .failure_probability_bound import failure_probability_bound

__all__ = ["error_rate_bound_certificate", "conformal_rank", "conformal_threshold",
           "prediction_set", "conformal_coverage_certificate"]


def error_rate_bound_certificate(*, risk, outcomes: Iterable[int] | None = None,
                                 items: int | None = None, errors: int | None = None,
                                 bound=None) -> dict:
    """An ``error-rate-bound`` certificate: the test set shows that the error rate is at most
    ``bound`` at confidence ``1 − risk``. Give ``outcomes`` (one entry per test item, ``0`` or
    ``False`` for a correct item, ``1`` or ``True`` for an error; the checker counts them) or
    the counts ``items`` and ``errors``. Without ``bound``, the least one on a grid of
    ``1/10000`` (``failure_probability_bound``: the Clopper–Pearson bound rounded up)."""
    cert: dict = {"kind": "error-rate-bound"}
    if outcomes is not None:
        outcomes = [int(bool(o)) for o in outcomes]
        items, errors = len(outcomes), sum(outcomes)
        cert["outcomes"] = outcomes
    else:
        if items is None or errors is None:
            raise ValueError("give outcomes, or items and errors")
        cert.update(items=items, errors=errors)
    if bound is None:
        bound = failure_probability_bound(items, errors, risk, fast=True)
    cert.update(bound=fraction_text(Fraction(bound)), risk=fraction_text(Fraction(risk)))
    return cert


def conformal_rank(n: int, risk) -> int:
    """The rank ``⌈(n + 1)(1 − risk)⌉`` (from 1) of the conformal threshold among ``n``
    calibration scores."""
    return ceil((n + 1) * (1 - Fraction(risk)))


def conformal_threshold(scores: Sequence, risk) -> Fraction:
    """The threshold of split conformal prediction: the calibration score of rank
    ``⌈(n + 1)(1 − risk)⌉`` from the smallest. Raises ``ValueError`` when the rank is above
    ``n`` (too few calibration items for this coverage: the threshold would be infinite)."""
    exact = sorted(Fraction(s) for s in scores)
    k = conformal_rank(len(exact), risk)
    if not 1 <= k <= len(exact):
        raise ValueError(f"{len(exact)} calibration scores are too few (or the risk is not "
                         f"between 0 and 1): the rank is {k}")
    return exact[k - 1]


def prediction_set(scores: Sequence, threshold) -> list[int]:
    """The labels (positions in ``scores``, from 0) whose score is at most the threshold."""
    q = Fraction(threshold)
    return [i for i, s in enumerate(scores) if Fraction(s) <= q]


def conformal_coverage_certificate(*, scores: Sequence, risk, threshold=None,
                                   tests: Sequence | None = None) -> dict:
    """A ``conformal-coverage`` certificate: with ``threshold`` (by default
    ``conformal_threshold``), the prediction sets cover the true answer with probability at
    least ``1 − risk`` for exchangeable data. ``scores`` are the scores of the true answers on
    the calibration items. ``tests`` lists test items as ``(label_scores, label)`` (``label``
    may be ``None``): their prediction sets are written and recomputed by the checker."""
    q = conformal_threshold(scores, risk) if threshold is None else Fraction(threshold)
    cert: dict = {"kind": "conformal-coverage",
                  "scores": [fraction_text(Fraction(s)) for s in scores],
                  "risk": fraction_text(Fraction(risk)), "threshold": fraction_text(q)}
    if tests is not None:
        items = []
        for label_scores, label in tests:
            item: dict = {"scores": [fraction_text(Fraction(s)) for s in label_scores]}
            if label is not None:
                item["label"] = int(label)
            item["set"] = prediction_set(label_scores, q)
            items.append(item)
        cert["tests"] = items
    return cert
