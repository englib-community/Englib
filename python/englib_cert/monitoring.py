"""Producers for a model in service: ``conformal-shift-monitor`` (an alarm for a change, with a
bounded probability of ever being false)."""

from __future__ import annotations

import secrets
from bisect import bisect_left
from fractions import Fraction
from math import ceil
from typing import Iterable, Sequence

from ._common import fraction_text

__all__ = ["ShiftMonitor", "shift_monitor_certificate"]


class ShiftMonitor:
    """The betting rule ``restarting-ranks-v1``, item by item, in service.

    >>> m = ShiftMonitor(reference=reference_scores, risk=Fraction(1, 100))
    >>> for score in stream:
    ...     if m.update(score):
    ...         break                       # the alarm: something changed
    >>> cert = m.certificate()

    Each item is ranked among all the earlier ones and six constant bets are placed on the rank;
    the wealth is what the bets have made of a start of 1, and the alarm is raised when it
    reaches ``1 / risk``. All arithmetic is in whole numbers, as in the checker, so the alarm is
    raised at the item where the checker says that it is due. Scores are kept as given and
    compared exactly. ``ties`` are the numbers that order equal scores: by default they are drawn
    at random as the items come, and written in the certificate only when two scores are equal."""

    RULE = "restarting-ranks-v1"
    PARTS = 4                                                   # a bet's size is in quarters
    BETS = ((True, 4), (False, 4), (True, 2), (False, 2), (True, 1), (False, 1))
    UNIT = 2 ** 100                                             # the starting wealth of 1
    TIE_BITS = 62                                               # of a random tie number

    def __init__(self, *, risk, reference: Iterable = (), reference_ties: Iterable = ()):
        self.risk = Fraction(risk)
        if not 0 < self.risk < 1:
            raise ValueError("risk: must be between 0 and 1")
        self.level = ceil(self.UNIT / self.risk)
        self.reserve, self.stakes = self.UNIT, [0] * len(self.BETS)
        self.scores: list = []
        self.ties: list[int] = []
        self.alarm: int | None = None
        self._sorted: list = []
        ref, ref_ties = list(reference), list(reference_ties)
        for i, s in enumerate(ref):
            self._rank(s, ref_ties[i] if ref_ties else None)
        self.reference = len(ref)

    @property
    def wealth(self) -> Fraction:
        """The wealth after the last item, from a start of 1."""
        return Fraction(self.reserve + sum(self.stakes), self.UNIT)

    def _rank(self, score, tie: int | None) -> int:
        tie = secrets.randbits(self.TIE_BITS) if tie is None else int(tie)
        item = (score, tie)
        r = bisect_left(self._sorted, item)
        if r < len(self._sorted) and self._sorted[r] == item:
            raise ValueError(f"ties: item {len(self.scores)} has the score and the tie number of "
                             "an earlier one")
        self._sorted.insert(r, item)
        self.scores.append(score)
        self.ties.append(tie)
        return r

    def update(self, score, tie: int | None = None) -> bool:
        """One more item, in the order they come. ``True`` once the alarm was raised."""
        r = self._rank(score, tie)
        if self.alarm is not None:
            return True
        t = len(self.scores)
        s = t - self.reference
        k = s.bit_length() - 1
        n = len(self.BETS)
        a = min(self.UNIT // (n * 2 ** k * ((k + 1) * (k + 2))), self.reserve // n)
        self.reserve -= n * a
        self.stakes = [
            (c + a) * ((self.PARTS - h) * t + h * (2 * (r if up else t - 1 - r) + 1))
            // (self.PARTS * t) for (up, h), c in zip(self.BETS, self.stakes)]
        if self.level <= self.reserve + sum(self.stakes):
            self.alarm = s - 1
        return self.alarm is not None

    def certificate(self) -> dict:
        """The ``conformal-shift-monitor`` certificate of the log so far."""
        ref = self.reference
        text = [fraction_text(Fraction(s)) for s in self.scores]
        cert: dict = {"kind": "conformal-shift-monitor", "rule": self.RULE,
                      "reference": text[:ref], "scores": text[ref:],
                      "risk": fraction_text(self.risk)}
        if any(a[0] == b[0] for a, b in zip(self._sorted, self._sorted[1:])):
            cert["ties"] = list(self.ties)
        if self.alarm is not None:
            cert["alarm"] = self.alarm
        return cert


def shift_monitor_certificate(*, scores: Sequence, risk, reference: Sequence = (),
                              ties: Sequence[int] | None = None) -> dict:
    """A ``conformal-shift-monitor`` certificate of a whole log: ``reference`` scores from when
    the model was known to work, then ``scores`` in the order they came. It holds the position in
    ``scores`` of the item at which the alarm is due, if any. ``ties`` gives one number per item,
    the reference ones first; by default they are drawn at random."""
    ties = None if ties is None else list(ties)
    if ties is not None and len(ties) != len(reference) + len(scores):
        raise ValueError("ties: one number per item, the reference ones first")
    n = len(reference)
    m = ShiftMonitor(risk=risk, reference=reference, reference_ties=ties[:n] if ties else ())
    for i, s in enumerate(scores):
        m.update(s, ties[n + i] if ties else None)
    return m.certificate()
