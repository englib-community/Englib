"""Producers for a model in service: ``conformal-shift-monitor`` (an alarm for a change, with a
bounded probability of ever being false), ``conformal-groups`` (prediction sets with a promise
for each class or operating region), ``conformal-alarm`` (an alarm for unusual inputs) and
``conformal-risk-control`` (a parameter that keeps an expected loss within a bound)."""

from __future__ import annotations

import secrets
from bisect import bisect_left
from fractions import Fraction
from math import ceil
from typing import Iterable, Mapping, Sequence

from ._common import fraction_text
from .conformal import conformal_rank

__all__ = ["ShiftMonitor", "shift_monitor_certificate", "group_threshold",
           "conformal_groups_certificate", "conformal_alarm_certificate",
           "conformal_risk_control_certificate"]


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


def group_threshold(scores: Sequence, risk) -> Fraction | None:
    """The conformal threshold of one group of calibration items: the score of rank
    ``⌈(n + 1)(1 − risk)⌉`` from the smallest, or ``None`` when the group has too few items."""
    k = conformal_rank(len(scores), risk)
    return Fraction(sorted(scores)[k - 1]) if 1 <= k <= len(scores) else None


def _groups(groups: Mapping, risk, thresholds: Mapping | None) -> tuple[list[dict], list]:
    """The groups as a certificate holds them, and their thresholds."""
    risk = Fraction(risk)
    if not 0 < risk < 1:
        raise ValueError("risk: must be between 0 and 1")
    out, found = [], []
    for name, scores in groups.items():
        q = group_threshold(scores, risk)
        if thresholds is not None and name in thresholds:
            q = None if thresholds[name] is None else Fraction(thresholds[name])
        item: dict = {"name": str(name), "scores": [fraction_text(Fraction(s)) for s in scores]}
        if q is not None:
            item["threshold"] = fraction_text(q)
        out.append(item)
        found.append(q)
    return out, found


def conformal_groups_certificate(*, by: str, groups: Mapping, risk, tests: Sequence = (),
                                 thresholds: Mapping | None = None) -> dict:
    """A ``conformal-groups`` certificate: prediction sets that hold the true answer with
    probability at least ``1 − risk`` within each group. ``groups`` gives, by name, the scores of
    the true answers of the group's calibration items. With ``by="class"`` the groups are the
    classes, in the order of the answers; with ``by="region"`` the group of an item is known from
    its input. ``tests`` lists items as ``(answer_scores, region, label)``, where ``region`` is a
    group's name (``None`` for classes) and ``label`` the position of the true answer or ``None``.
    A group with too few items gets no threshold: all its answers are kept."""
    if by not in ("class", "region"):
        raise ValueError('by: "class" or "region"')
    items, qs = _groups(groups, risk, thresholds)
    names = list(groups)
    cert: dict = {"kind": "conformal-groups", "by": by, "risk": fraction_text(Fraction(risk)),
                  "groups": items}
    out = []
    for scores, region, label in tests:
        at = (lambda y: qs[y]) if by == "class" else (lambda _, g=names.index(region): qs[g])
        test: dict = {"scores": [fraction_text(Fraction(s)) for s in scores]}
        if by == "region":
            test["group"] = names.index(region)
        if label is not None:
            test["label"] = int(label)
        test["set"] = [y for y, s in enumerate(scores) if at(y) is None or Fraction(s) <= at(y)]
        out.append(test)
    if out:
        cert["tests"] = out
    return cert


def conformal_alarm_certificate(*, groups: Mapping, risk, inputs: Sequence = (),
                                thresholds: Mapping | None = None) -> dict:
    """A ``conformal-alarm`` certificate: an input like the calibration ones raises an alarm with
    probability at most ``risk`` within its group. ``groups`` gives, by name, the scores of the
    calibration inputs (large when an input is unusual); ``inputs`` lists the inputs to judge as
    ``(score, group_name)``. An input raises an alarm when its score is above the threshold of
    its group. A group with too few items gets no threshold, and raises no alarm."""
    items, qs = _groups(groups, risk, thresholds)
    at = {name: i for i, name in enumerate(groups)}
    cert: dict = {"kind": "conformal-alarm", "risk": fraction_text(Fraction(risk)),
                  "groups": items}
    if len(inputs):
        cert["inputs"] = [{"score": fraction_text(Fraction(s)), "group": at[g]}
                          for s, g in inputs]
        cert["alarms"] = [i for i, (s, g) in enumerate(inputs)
                          if qs[at[g]] is not None and Fraction(s) > qs[at[g]]]
    return cert


def conformal_risk_control_certificate(*, losses: Sequence[Sequence], risk, bound,
                                       parameters: Sequence | None = None,
                                       chosen: int | None = None) -> dict:
    """A ``conformal-risk-control`` certificate (arXiv:2208.02814): the expected loss of a new
    item at the chosen value of the parameter is at most ``risk``. ``losses`` has a row per
    calibration item and a column per value; no loss is above ``bound`` or grows along its row,
    and the last one is at most ``risk``. By default, the first value is chosen where the losses
    and ``bound`` add up to at most ``risk (n + 1)``, or the last one."""
    rows = [[Fraction(x) for x in row] for row in losses]
    a, b, n, m = Fraction(risk), Fraction(bound), len(rows), len(rows[0])
    for i, row in enumerate(rows):
        if len(row) != m:
            raise ValueError(f"losses[{i}]: {len(row)} values, not {m}")
        if any(x < y for x, y in zip(row, row[1:])):
            raise ValueError(f"losses[{i}]: the loss grows with the parameter")
        if row[0] > b or row[-1] < 0:
            raise ValueError(f"losses[{i}]: a loss is not between 0 and the bound")
        if row[-1] > a:
            raise ValueError(f"losses[{i}]: the last loss is above the risk (add a value of the "
                             'parameter that means "do not use the output", with loss 0)')
    if chosen is None:
        chosen = next((j for j in range(m) if sum(r[j] for r in rows) + b <= a * (n + 1)), m - 1)
    cert: dict = {"kind": "conformal-risk-control", "risk": fraction_text(a),
                  "bound": fraction_text(b),
                  "losses": [[fraction_text(x) for x in row] for row in rows],
                  "chosen": int(chosen)}
    if parameters is not None:
        cert["parameters"] = [fraction_text(Fraction(p)) for p in parameters]
    return cert
