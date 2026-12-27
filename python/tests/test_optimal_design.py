"""Tests of the ``optimal-design`` producer (pure Python, no checker needed)."""

import itertools
import random
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (OptimalDesignNotShown, optimal_design_certificate,  # noqa: E402
                         optimal_plan, quadratic_model, relative_efficiency)
from englib_cert._common import read_fraction  # noqa: E402
from englib_cert.optimal_design import _exps, _info, _inverse, _quad, _row  # noqa: E402

SQUARE = {"x": (-1, 1), "y": (-1, 1)}
QUAD = quadratic_model("xy")


def shares(plan):
    n = sum(v for _, v in plan)
    return {tuple(x): float(v / n) for x, v in plan}


class OptimalDesign(unittest.TestCase):
    def test_known_plans(self):
        """The ends for a line; the ends and the middle for a parabola; +-1/sqrt(5) for a cubic."""
        x = {"x": (-1, 1)}
        self.assertEqual(shares(optimal_plan(x, [[], ["x"]])), {(-1,): 0.5, (1,): 0.5})
        for v in shares(optimal_plan(x, [[], ["x"], ["x", "x"]])).values():
            self.assertAlmostEqual(v, 1 / 3, 3)
        cubic = shares(optimal_plan(x, [["x"] * n for n in range(4)]))
        self.assertEqual({round(abs(float(k[0])), 2) for k in cubic}, {1, 0.45})
        # two factors, quadratic: corners, sides and centre
        best = shares(optimal_plan(SQUARE, QUAD))
        self.assertAlmostEqual(best[(1, 1)], 0.1458, 3)
        self.assertAlmostEqual(best[(1, 0)], 0.0802, 3)
        self.assertAlmostEqual(best[(0, 0)], 0.0962, 3)

    def test_exact_efficiencies(self):
        nine = list(itertools.product((-1, 0, 1), repeat=2))
        c = optimal_design_certificate(SQUARE, QUAD, nine)
        self.assertEqual(c["efficiency"], "24/29")
        self.assertNotIn("cells", c)
        best = optimal_plan(SQUARE, QUAD)
        e = relative_efficiency("xy", QUAD, nine, best)
        self.assertGreater(e, 24 / 29)
        self.assertAlmostEqual(e, 0.974, 3)
        with self.assertRaises(OptimalDesignNotShown) as err:
            optimal_design_certificate(SQUARE, QUAD, nine, efficiency=0.83)
        self.assertAlmostEqual(err.exception.efficiency, 24 / 29)
        parabola = optimal_design_certificate({"x": (-1, 1)}, [[], ["x"], ["x", "x"]],
                                              [[-1], [0], [1]])
        self.assertEqual(parabola["efficiency"], 1)

    def test_bound_holds_on_random_plans(self):
        """The bound is true at random points, and no random plan beats the efficiency."""
        rng = random.Random(4)
        for _ in range(25):
            k = rng.randint(1, 2)
            names = "xy"[:k]
            box = {n: (F(rng.randint(-3, 0)), F(rng.randint(1, 3))) for n in names}
            model = [t for t in quadratic_model(names) if not t or rng.random() < 0.8]
            exps = _exps(list(names), model)

            def some():
                return [a + (b - a) * F(rng.randint(0, 8), 8) for a, b in box.values()]
            tests = [some() for _ in range(len(model) + 4)]
            try:
                c = optimal_design_certificate(box, model, tests)
            except ValueError as e:
                self.assertRegex(str(e), "cannot fit|no proof")
                continue
            e = read_fraction(c["efficiency"])
            n = [read_fraction(t["times"]) for t in c["tests"]]
            rows = [_row(exps, [read_fraction(v) for v in t["at"]]) for t in c["tests"]]
            G, det = _inverse(_info(rows, [v / sum(n) for v in n]))
            for _ in range(60):
                self.assertLessEqual(_quad(G, _row(exps, some())) * e, len(model))
            for _ in range(20):
                other = [_row(exps, some()) for _ in range(len(model) + 1)]
                w = [F(rng.randint(1, 5)) for _ in other]
                d2 = _inverse(_info(other, [v / sum(w) for v in w]))[1]
                self.assertLessEqual(d2 * e ** len(model), det)

    def test_whole_numbers_and_candidates(self):
        plan = optimal_plan(SQUARE, QUAD, tests=13)
        self.assertEqual(sum(n for _, n in plan), 13)
        usual = [([a, b], 1) for a, b in itertools.product((-1, 0, 1), repeat=2)] + [([0, 0], 4)]
        self.assertGreater(relative_efficiency("xy", QUAD, plan, usual), 1.1)
        pts = [[a, b] for a in range(5) for b in range(5) if a + b <= 5]
        plan = optimal_plan(["x", "y"], QUAD, candidates=pts)
        c = optimal_design_certificate(["x", "y"], QUAD, plan, candidates=pts)
        self.assertGreater(read_fraction(c["efficiency"]), F(99, 100))
        self.assertEqual(len(c["candidates"]), len(pts))

    def test_refusals(self):
        with self.assertRaises(ValueError):
            optimal_design_certificate(SQUARE, QUAD, [[a, b] for a in (-1, 1) for b in (-1, 1)])
        with self.assertRaises(ValueError):
            optimal_design_certificate(SQUARE, [[], ["x"]], [[-1, 0], [2, 0]])
        with self.assertRaises(ValueError):
            optimal_plan(["x"], [[], ["x"]])
        with self.assertRaises(ValueError):
            optimal_plan(SQUARE, QUAD, tests=5)


if __name__ == "__main__":
    unittest.main()
