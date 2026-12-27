"""Tests of the ``laminate`` producer: its stiffness against published numbers and hand solutions,
and the checker against the calculation in floating point on random laminates."""

import math
import os
import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (check, laminate_certificate, laminate_peak,  # noqa: E402
                         laminate_stiffness, ply_direction)
from englib_cert.laminate import _solve  # noqa: E402

NATIVE = ROOT / ".lake" / "build" / "bin" / "englib-check"
CHECKER = os.environ.get("ENGLIB_CHECKER") or (str(NATIVE) if NATIVE.exists() else None)
CARBON = {"e1": 140e3, "e2": 10e3, "g12": 5e3, "nu12": 0.3, "xt": 1500, "xc": 1200, "yt": 50,
          "yc": 250, "s": 70, "f12": -5e-6}
#: A. T. Nettles, NASA RP-1351, 1994, example 1: moduli in lb/in².
NASA = {"m": {"e1": 20.01e6, "e2": 1.301e6, "g12": 1.001e6, "nu12": 0.3}}


class Laminate(unittest.TestCase):

    def test_published_numbers(self):
        """Examples 7 and 8 of NASA RP-1351: two plies of 0.005 in at 0 and 45 degrees, and a
        moment of 2.5 in-lb/in."""
        for plies, sign in (([("m", 0, 0.005), ("m", 45, 0.005)], 1),
                            ([("m", 45, 0.005), ("m", 0, 0.005)], -1)):
            k = laminate_stiffness(NASA, plies)
            d = _solve(k, [0, 0, 0, 2.5, 0, 0])
            # the curvatures are the moment times 2.05, -0.366, -1.37 (rounded, within 2 %)
            for got, want in zip(d[3:], (2.05, -0.366, -1.37)):
                self.assertLess(abs(got / 2.5 - want), 0.02 * abs(want))
            # the strain is 0 near z = 0.002 in, on the side of the ply at 0 degrees or the other
            self.assertAlmostEqual(abs(d[0] / d[3]), 0.002, places=4)
            self.assertAlmostEqual(abs(d[0]), 0.0102, places=3)

    def test_directions(self):
        for a in (0, 90, 45, -45, 30, -60, 12.5, 135, 180, -90):
            c, s = ply_direction(a)
            self.assertEqual(c * c + s * s, 1)
            off = math.degrees(math.atan2(s, c)) - a
            self.assertLess(abs((off + 90) % 180 - 90), 1e-9)
        self.assertEqual(ply_direction(0), (1, 0))
        self.assertEqual(ply_direction(90), (0, 1))

    def test_one_ply_in_bending(self):
        v, _ = laminate_peak("max-stress", {"m": CARBON}, [("m", 0, 0.25)], moments=(5, 0, 0))
        self.assertAlmostEqual(v, 6 * 5 / 0.25 ** 2 / 1200, places=12)

    @unittest.skipUnless(CHECKER, "needs the checker")
    def test_against_floating_point(self):
        rng = random.Random(1)
        certs, want = [], []
        for k in range(40):
            plies = [("m", rng.choice([0, 45, -45, 90, 30, -60, rng.uniform(-90, 90)]),
                      rng.choice([0.125, 0.2, 0.25])) for _ in range(rng.randint(1, 8))]
            criterion = ("max-stress", "tsai-wu")[k % 2]
            loads = []
            for scale in (30, 10, 5, 3, 1, 1):
                a, b = sorted((rng.uniform(-scale, scale), rng.uniform(-scale, scale)))
                loads.append((a, b) if rng.random() < 0.5 else a)
            args = dict(forces=loads[:3], moments=loads[3:])
            v, _ = laminate_peak(criterion, {"m": CARBON}, plies, **args)
            certs.append(laminate_certificate(criterion, {"m": CARBON}, plies, **args))
            want.append(v)
        self.assertTrue(any(v < 1 for v in want) and any(v > 1 for v in want))
        for v, r in zip(want, check(certs, checker=CHECKER)):
            self.assertEqual(r.ok, v <= 1, (v, r.error))
            text = r.raw["summary"].split("at most ")[1] if r.ok else \
                r.error.split("reaches ")[1]
            got = float(text.split(" in ply")[0])
            self.assertLess(abs(got - v), 1e-5 * max(1, abs(v)))


if __name__ == "__main__":
    unittest.main()
