"""Tests of the ``shakedown`` producer: factors known by hand, and a simulation of the
elastic-plastic structure that must agree (no checker needed)."""

import importlib.util
import random
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (ShakedownCorner, ShakedownPart, frame_parts,  # noqa: E402
                         read_fraction, shakedown_certificate, shakedown_factor, truss_parts)

HAS_SCIPY = importlib.util.find_spec("scipy") is not None


def bar(name, flexibility, strength):
    """A bar beside the others: together they carry the one load."""
    return ShakedownPart(name, [{0: 1}], [[flexibility]], [([1], strength), ([-1], strength)])


def simulate(flex, strength, loads):
    """Bars side by side with one displacement: total plastic work after each load
    ``(force, imposed strains)``, by implicit steps solved exactly (the sum of the bar forces grows
    with the displacement, piece by piece)."""
    plastic, work, out = [F(0)] * len(flex), F(0), []
    for p, theta in loads:
        def forces(u):
            return [max(-c, min(c, (u - e - t) / f))
                    for f, c, e, t in zip(flex, strength, plastic, theta)]
        ends = sorted(e + t + s * c * f for f, c, e, t in zip(flex, strength, plastic, theta)
                      for s in (1, -1))
        k = next(i for i, u in enumerate(ends) if sum(forces(u)) >= p)
        lo, hi = ends[k - 1], ends[k]
        a, b = sum(forces(lo)), sum(forces(hi))
        s = forces(lo + (hi - lo) * (p - a) / (b - a))
        u = lo + (hi - lo) * (p - a) / (b - a)
        new = [u - t - f * x for f, x, t in zip(flex, s, theta)]
        work += sum(x * (y - e) for x, y, e in zip(s, new, plastic))
        plastic = new
        out.append(work)
    return out


@unittest.skipUnless(HAS_SCIPY, "needs SciPy")
class Shakedown(unittest.TestCase):

    def test_two_bars_known_by_hand(self):
        fro = [ShakedownCorner("a", [1]), ShakedownCorner("b", [-1])]
        self.assertEqual(shakedown_factor([bar("a", F(1, 3), 10), bar("b", 1, 10)], fro),
                         (F(40, 3), F(40, 3)))
        heat = [ShakedownCorner("cold", [9]), ShakedownCorner("hot", [9], {"a": [12]})]
        self.assertEqual(shakedown_factor([bar("a", 1, 10), bar("b", 1, 10)], heat),
                         (F(4, 3), F(4, 3)))

    def test_against_a_simulation(self):
        rng = random.Random(3)
        settled = 0
        for _ in range(25):
            n = rng.randint(2, 4)
            flex = [F(rng.randint(1, 6), 2) for _ in range(n)]
            strength = [F(rng.randint(2, 10)) for _ in range(n)]
            corners = [ShakedownCorner(str(i), [rng.randint(-4, 8)],
                                       {str(k): [rng.randint(0, 9)] for k in range(n)
                                        if rng.random() < 0.5}) for i in range(3)]
            parts = [bar(str(k), f, c) for k, (f, c) in enumerate(zip(flex, strength))]
            low, high = shakedown_factor(parts, corners)
            self.assertEqual(low, high)
            loads = [(F(c.load[0]), [F(c.imposed.get(str(k), [0])[0]) for k in range(n)])
                     for c in corners]

            def at(g, order):
                return simulate(flex, strength, [(g * loads[i][0], [g * t for t in loads[i][1]])
                                                 for i in order])
            g = low * F(9, 10)
            cert = shakedown_certificate(parts, corners, g)
            rho = [read_fraction(r[0]) for r in cert["residual"]]
            f = read_fraction(cert["factor"])
            bound = f / (f - g) * (g / f)**2 * sum(x * x * y for x, y in zip(rho, flex)) / 2
            work = at(g, [rng.randrange(3) for _ in range(60)])
            self.assertLessEqual(work[-1], bound)
            settled += work[-1] > 0
            above = high * F(11, 10)
            if all(abs(above * p) < sum(strength) for p, _ in loads):   # below collapse
                work = at(above, [0, 1, 2] * 40)
                self.assertGreater(work[-1], work[-4])
                self.assertEqual(shakedown_certificate(parts, corners, above).keys() & {"residual"},
                                 set())
        self.assertGreater(settled, 5)                  # it yields, then settles

    def test_truss_with_lengths_that_are_not_fractions(self):
        parts, at = truss_parts([(0, 0), (-1, 1), (1, 1)], [("a", 0, 1, 1, 1), ("b", 0, 2, 1, 1)],
                                {1: (True, True), 2: (True, True)})
        low, high = shakedown_factor(parts, [ShakedownCorner("down", [0, -1])])
        self.assertAlmostEqual(float(low), 2**0.5, 10)
        self.assertLessEqual(float(low), 2**0.5)
        self.assertEqual(set(at), {(0, 0), (0, 1)})

    def test_beam_fixed_at_both_ends(self):
        # a load P at mid span, 0 to P: collapse at 8 M / L; to and fro: elastic limit 8 M / L too
        parts, at = frame_parts([(0, 0), (1, 0), (2, 0)], [("l", 0, 1, 1, 1, 10**6, 1),
                                                           ("r", 1, 2, 1, 1, 10**6, 1)],
                                {0: (1, 1, 1), 2: (1, 1, 1)})

        def corner(p):
            load = [0] * len(at)
            load[at[1, 1]] = p
            return ShakedownCorner(str(p), load)
        for low in (0, -1):
            f, _ = shakedown_factor(parts, [corner(1), corner(low)])
            self.assertAlmostEqual(float(f), 4, 4)

    def test_wrong_data_is_refused(self):
        with self.assertRaisesRegex(ValueError, "at the limit"):
            shakedown_certificate([bar("a", 1, 10)], [ShakedownCorner("x", [5])], 2)
        with self.assertRaisesRegex(ValueError, "mechanism"):
            parts, _ = truss_parts([(0, 0), (1, 0)], [("a", 0, 1, 1, 1)], {1: (True, True)})
            shakedown_certificate(parts, [ShakedownCorner("x", [1, 0])])
        with self.assertRaisesRegex(ValueError, "above 0"):
            shakedown_certificate([bar("a", 1, 0)], [ShakedownCorner("x", [5])])


if __name__ == "__main__":
    unittest.main()
