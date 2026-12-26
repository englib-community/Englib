"""Tests of the producers for a model in service (no checker)."""

import random
import sys
import unittest
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (ShiftMonitor, conformal_alarm_certificate,  # noqa: E402
                         conformal_groups_certificate, conformal_risk_control_certificate,
                         group_threshold, shift_monitor_certificate)


def exact_wealth(scores, reference):
    """The rule in exact fractions, ranks by counting: written apart from the producer."""
    bets = [(sign, F(1, d)) for d in (1, 2, 4) for sign in (1, -1)]
    stakes, reserve, out = [F(0)] * 6, F(1), []
    for i, x in enumerate(scores):
        t, s = i + 1, i + 1 - reference
        if s <= 0:
            continue
        k = 0
        while 2 ** (k + 1) <= s:
            k += 1
        fresh = F(1, 2 ** k * (k + 1) * (k + 2))
        reserve -= fresh
        centred = F(2 * sum(y < x for y in scores[:i]) + 1 - t, t)
        stakes = [(c + fresh / 6) * (1 + sign * h * centred)
                  for (sign, h), c in zip(bets, stakes)]
        out.append(reserve + sum(stakes))
    return out


class Shift(unittest.TestCase):
    def test_rule_against_fractions(self):
        rng = random.Random(1)
        log = [rng.random() + (0.5 if i > 60 else 0) for i in range(120)]
        exact = exact_wealth(log, 20)
        m = ShiftMonitor(reference=log[:20], risk=F(1, 10 ** 40))
        for x, w in zip(log[20:], exact):
            m.update(x)
            self.assertTrue(0 <= w - m.wealth < w * F(1, 10 ** 20))

    def test_fair_over_every_order(self):
        total, high = F(0), 0
        for p in permutations(range(7)):
            m = ShiftMonitor(risk=F(2, 3), reference=p[:2])
            for x in p[2:]:
                if m.update(x):
                    break
            total += m.wealth
            high += m.alarm is not None
        self.assertLessEqual(total, 5040)
        self.assertGreater(total, 5039)
        self.assertGreater(high, 0)
        self.assertLessEqual(high, 5040 * 2 / 3)

    def test_certificate(self):
        rng = random.Random(2)
        ref = [rng.gauss(0, 1) for _ in range(100)]
        c = shift_monitor_certificate(reference=ref, scores=[rng.gauss(2, 1) for _ in range(60)],
                                      risk=F(1, 100))
        self.assertNotIn("ties", c)
        self.assertTrue(5 < c["alarm"] < 40)
        c = shift_monitor_certificate(reference=ref, scores=ref[:5], risk=F(1, 100))
        self.assertEqual(len(c["ties"]), 105)
        self.assertNotIn("alarm", c)
        with self.assertRaisesRegex(ValueError, "ties"):
            shift_monitor_certificate(scores=[1, 1], risk=F(1, 100), ties=[0, 0])
        with self.assertRaisesRegex(ValueError, "one number per item"):
            shift_monitor_certificate(scores=[1, 1], risk=F(1, 100), ties=[0])
        with self.assertRaisesRegex(ValueError, "risk"):
            ShiftMonitor(risk=1)

    def test_false_alarms(self):
        alarms = 0
        for seed in range(300):
            rng = random.Random(seed)
            m = ShiftMonitor(risk=F(1, 5))
            alarms += any(m.update(rng.randrange(5)) for _ in range(300))  # many ties
        self.assertLess(alarms, 80)  # at most 60 expected; 80 is 2.9 deviations above


class Groups(unittest.TestCase):
    def test_threshold(self):
        self.assertEqual(group_threshold(range(1, 10), F(1, 10)), 9)
        self.assertIsNone(group_threshold(range(1, 9), F(1, 10)))
        self.assertIsNone(group_threshold([], F(1, 10)))

    def test_coverage_over_every_order(self):
        """Every item of a list with ties in turn is the new one: the promise of each group."""
        rng = random.Random(4)
        for _ in range(200):
            risk = F(rng.randint(1, 9), 10)
            items = [(rng.randrange(6), rng.choice("ab")) for _ in range(rng.randint(2, 25))]
            for g in "ab":
                own = [s for s, h in items if h == g]
                covered = 0
                for i, s in enumerate(own):
                    q = group_threshold(own[:i] + own[i + 1:], risk)
                    covered += q is None or s <= q
                self.assertGreaterEqual(covered, (1 - risk) * len(own))

    def test_certificates(self):
        groups = {"day": range(20), "night": range(3)}
        c = conformal_groups_certificate(by="region", groups=groups, risk=F(1, 10), tests=[
            ([18, 19], "day", 0), ([18, 99], "night", None)])
        self.assertEqual([t["set"] for t in c["tests"]], [[0], [0, 1]])
        self.assertNotIn("threshold", c["groups"][1])
        a = conformal_alarm_certificate(groups=groups, risk=F(1, 10),
                                        inputs=[(18, "day"), (19, "day"), (99, "night")])
        self.assertEqual(a["alarms"], [1])
        with self.assertRaisesRegex(ValueError, "class"):
            conformal_groups_certificate(by="colour", groups=groups, risk=F(1, 10))


class RiskControl(unittest.TestCase):
    def test_over_every_order(self):
        """Every item in turn is the new one: the mean loss at the chosen value is within the
        risk."""
        rng = random.Random(5)
        for _ in range(200):
            risk = F(rng.randint(1, 9), 10)
            rows = [sorted((F(rng.randint(0, 4), 4) for _ in range(5)), reverse=True) + [F(0)]
                    for _ in range(rng.randint(2, 20))]
            total = F(0)
            for i, new in enumerate(rows):
                c = conformal_risk_control_certificate(losses=rows[:i] + rows[i + 1:], risk=risk,
                                                       bound=1)
                total += new[c["chosen"]]
            self.assertLessEqual(total, risk * len(rows))

    def test_refusals(self):
        for rows, why in (([[0, 1, 0]], "grows"), ([[2, 0]], "between"), ([[1, 1]], "do not use"),
                          ([[1, 0], [0]], "values")):
            with self.assertRaisesRegex(ValueError, why):
                conformal_risk_control_certificate(losses=rows, risk=F(1, 10), bound=1)


if __name__ == "__main__":
    unittest.main()
