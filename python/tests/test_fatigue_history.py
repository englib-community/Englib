"""Tests of the ``fatigue-history`` producer: its rainflow count against another algorithm (the
three-point one, written here on its own), and the checker's damage against a sum in floating
point."""

import math
import os
import random
import sys
import tempfile
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (check, fatigue_history_certificate,  # noqa: E402
                         fatigue_history_damage, rainflow_cycles)

NATIVE = ROOT / ".lake" / "build" / "bin" / "englib-check"
CHECKER = os.environ.get("ENGLIB_CHECKER") or (str(NATIVE) if NATIVE.exists() else None)


def three_point(loads):
    """Counts ``{(least, greatest): number of cycles}`` by the three-point method: a step not
    larger than the next one is a cycle, half a cycle when it starts at the first point still
    open; the steps left are half cycles."""
    pts = [x for i, x in enumerate(loads) if i == 0 or x != loads[i - 1]]
    pts = [x for i, x in enumerate(pts) if i in (0, len(pts) - 1)
           or (x - pts[i - 1]) * (pts[i + 1] - x) < 0]
    out = {}

    def add(x, y, n):
        key = (min(x, y), max(x, y))
        out[key] = out.get(key, 0) + n

    open_ = []
    for x in pts:
        open_.append(x)
        while len(open_) >= 3 and abs(open_[-2] - open_[-3]) <= abs(open_[-1] - open_[-2]):
            if len(open_) == 3:
                add(open_[0], open_[1], 0.5)
                open_.pop(0)
            else:
                add(open_[-3], open_[-2], 1)
                del open_[-3:-1]
    for x, y in zip(open_, open_[1:]):
        add(x, y, 0.5)
    return out


def counts(full, half):
    """The counts of ``rainflow_cycles`` in the form of ``three_point``."""
    out = {}
    for cycles, n in ((full, 1), (half, 0.5)):
        for x, y in cycles:
            key = (min(x, y), max(x, y))
            out[key] = out.get(key, 0) + n
    return out


class FatigueHistory(unittest.TestCase):

    def test_the_two_algorithms_agree(self):
        rng = random.Random(1)
        for k in range(3000):
            n = rng.randint(1, 40)
            width = rng.choice([2, 5, 1000])          # many equal steps, or few
            loads = [rng.randint(-width, width) for _ in range(n)]
            self.assertEqual(counts(*rainflow_cycles(loads)), three_point(loads), loads)
            top = loads.index(max(loads))
            around = loads[top:] + loads[:top] + [max(loads)]
            got = counts(*rainflow_cycles(loads, repeating=True))
            self.assertEqual(got, three_point(around), loads)
            if len(set(loads)) > 1:                   # the largest range is counted
                self.assertIn((min(loads), max(loads)), got)

    def test_repeating_is_the_limit_of_many_repeats(self):
        """The damage per repeat of a long history of copies tends to that of one repeat."""
        rng = random.Random(4)
        curve = {"stress": "range", "constant": 10 ** 9, "slope": 3, "range": [1, 10 ** 6]}
        for _ in range(20):
            loads = [rng.randint(-50, 50) for _ in range(30)]
            one = fatigue_history_damage(loads, curve, repeats=1)
            many = fatigue_history_damage(loads * 400, curve)
            self.assertLess(abs(many / 400 - one), 0.02 * one)

    @unittest.skipUnless(CHECKER, "needs the checker")
    def test_damage(self):
        rng = random.Random(2)
        certs, truth, power = [], [], []
        for k in range(50):
            loads = [round(rng.gauss(2, 4), 2) for _ in range(rng.randint(2, 60))]
            strength = rng.choice([None, 900])
            below = rng.choice(["as-least", "no-damage"])
            law = k % 2 == 0
            stress = rng.choice(["range", "amplitude"])
            if law:
                curve = {"stress": stress, "constant": 10 ** 10, "slope": rng.randint(1, 5),
                         "range": [30, 2000]}
            else:
                pts, s, n = [], 30, 10 ** 8
                while s < 2000:
                    pts.append([s, n])
                    r = F(rng.randint(11, 16), 10)
                    s, n = s * r, n / r ** rng.randint(1, 6)
                curve = {"stress": stress, "points": pts + [[s, n]]}
            scale = (rng.choice([5, 9.5]), rng.choice([10, 20]))
            repeats = rng.choice([None, 1, 1000])
            args = dict(repeats=repeats, strength=strength, below=below)
            d = fatigue_history_damage(loads, curve, scale=scale[1], **args)
            if not 0 < d < math.inf:
                continue
            for s in (scale[0], sum(scale) / 2):       # the damage grows with the scale
                self.assertLessEqual(fatigue_history_damage(loads, curve, scale=s, **args),
                                     d * (1 + 1e-12))
            for g in (0.9999, 1.0001 if law else 1.02):
                certs.append(fatigue_history_certificate(loads, curve, limit=d * g, scale=scale,
                                                         **args))
                truth.append(g)
                power.append(law)
        self.assertGreater(len(certs), 50)
        for c, g, law, r in zip(certs, truth, power, check(certs, checker=CHECKER)):
            self.assertEqual(r.ok, g > 1, (c, r.error))

    @unittest.skipUnless(CHECKER, "needs the checker")
    def test_a_file(self):
        rng = random.Random(3)
        loads = [rng.gauss(0, 30) for _ in range(3000)]
        curve = {"stress": "range", "constant": 10 ** 12, "slope": 3, "range": [1, 1000]}
        with tempfile.TemporaryDirectory() as tmp:
            a = fatigue_history_certificate(loads, curve, limit=1, repeats=10, directory=tmp)
            b = fatigue_history_certificate(loads, curve, limit=1, repeats=10)
            ra, rb = check([a, b], checker=CHECKER, base=tmp)
        self.assertTrue(ra.ok, ra.error)
        self.assertEqual(ra.raw["summary"], rb.raw["summary"])


if __name__ == "__main__":
    unittest.main()
