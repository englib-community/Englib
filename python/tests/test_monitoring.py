"""Tests of the producers for a model in service (no checker)."""

import random
import sys
import unittest
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import ShiftMonitor, shift_monitor_certificate  # noqa: E402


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


if __name__ == "__main__":
    unittest.main()
