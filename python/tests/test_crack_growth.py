"""Tests of the ``crack-growth`` producer, and of the checker against the closed form of the
integral and against cracks grown cycle by cycle in floating point."""

import math
import os
import random
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (check, crack_growth_certificate, crack_growth_cycles,  # noqa: E402
                         formula_value, inp, table)

NATIVE = ROOT / ".lake" / "build" / "bin" / "englib-check"
CHECKER = os.environ.get("ENGLIB_CHECKER") or (str(NATIVE) if NATIVE.exists() else None)
TABLE = [(0, 1), (F(1, 5), F(5, 4)), (F(1, 2), 2), (F(3, 4), 4)]


def closed_form(y, ds, c, m, a0, a1):
    """The integral for a constant geometry factor."""
    p = 1 - m / 2
    ends = math.log(a1 / a0) if p == 0 else (a1 ** p - a0 ** p) / p
    return ends / (c * (y * ds * math.sqrt(math.pi)) ** m)


class CrackGrowth(unittest.TestCase):

    def test_the_integral(self):
        rng = random.Random(1)
        for _ in range(50):
            y, ds, m = rng.uniform(0.5, 2), rng.uniform(20, 300), rng.choice([2, 2.7, 3, 4])
            a0 = rng.uniform(0.1, 2)
            a1 = a0 * rng.uniform(1.5, 40)
            args = dict(stress_range=ds, constant=1e-12, exponent=m, first_size=a0,
                        critical_size=a1)
            want = closed_form(y, ds, 1e-12, m, a0, a1)
            self.assertLess(abs(crack_growth_cycles(y, **args) - want), 1e-9 * want)

    @unittest.skipUnless(CHECKER, "needs the checker")
    def test_cycles_proved(self):
        """Just below the integral at the worst ends the claim is proved; above it, never."""
        rng = random.Random(2)
        certs, want, runs = [], [], []
        for _ in range(12):
            ds, m = rng.uniform(150, 300), rng.choice([2.5, 3, F(16, 5)])
            c, a0 = rng.choice([1e-9, 3e-9]), rng.uniform(0.5, 1.5)
            w = rng.uniform(40, 60)
            y = table(inp(0) / inp(1), TABLE)
            a1 = 0.5 * w
            n = crack_growth_cycles(y, stress_range=ds, constant=c, exponent=float(m),
                                    first_size=a0, critical_size=a1, inputs=[w])
            runs.append((y, ds, c, float(m), a0, a1, w, n))
            for g in (0.97, 1.0001):
                certs.append(crack_growth_certificate(
                    y, inputs=[("W", w, w * 1.05)], stress_range=(ds / 2, ds),
                    constant=(c / 3, c), exponent=m, first_size=(a0 / 2, a0), critical_size=a1,
                    cycles=int(n * g) + (g > 1)))
                want.append(g < 1)
        for cert, ok, r in zip(certs, want, check(certs, checker=CHECKER)):
            self.assertEqual(r.ok, ok, r.error)
            if not ok:
                self.assertTrue(r.error.startswith("not proved"), r.error)
        for y, ds, c, m, a0, a1, w, n in runs[:4]:      # the crack itself, cycle after cycle
            a = a0
            for _ in range(int(n * 0.97)):
                k = formula_value(y, [a, w]) * ds * math.sqrt(math.pi * a)
                a += c * k ** m
            self.assertLessEqual(a, a1)

    def test_wrong_arguments(self):
        args = dict(stress_range=1, constant=1, exponent=3, first_size=1, critical_size=2,
                    cycles=1)
        with self.assertRaises(ValueError):
            crack_growth_certificate(1, toughness=5, **args)
        c = crack_growth_certificate(1.12, **args)
        self.assertEqual(c["geometry"], {"const": c["geometry"]["const"]})
        self.assertEqual(F(str(c["geometry"]["const"])), F(112, 100))


if __name__ == "__main__":
    unittest.main()
