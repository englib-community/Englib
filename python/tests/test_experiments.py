"""Tests of the ``design-of-experiments`` producer (pure Python, no checker needed)."""

import itertools
import math
import random
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (ExperimentConfused, estimate_effects, experiment_certificate,  # noqa: E402
                         factorial_plan, fractional_plan)
from englib_cert._common import read_fraction  # noqa: E402

#: Usual fractions with two levels and their resolution (NIST/SEMATECH e-Handbook, table 3.17,
#: section 5.3.3.4.7); the generators are the usual ones.
TABLE = [("ABC", {"C": "AB"}, 3), ("ABCD", {"D": "ABC"}, 4), ("ABCDE", {"E": "ABCD"}, 5),
         ("ABCDE", {"D": "AB", "E": "AC"}, 3), ("ABCDEF", {"F": "ABCDE"}, 6),
         ("ABCDEF", {"E": "ABC", "F": "BCD"}, 4), ("ABCDEF", {"D": "AB", "E": "AC", "F": "BC"}, 3),
         ("ABCDEFG", {"F": "ABCD", "G": "ABDE"}, 4),
         ("ABCDEFG", {"E": "ABC", "F": "BCD", "G": "ACD"}, 4),
         ("ABCDEFG", {"D": "AB", "E": "AC", "F": "BC", "G": "ABC"}, 3),
         ("ABCDEFGH", {"G": "ABCD", "H": "ABEF"}, 5),
         ("ABCDEFGHJ", {"E": "ABC", "F": "BCD", "G": "ACD", "H": "ABD", "J": "ABCD"}, 3)]


def value(cert, term, x):
    return math.prod((x[cert["factors"].index(f)] for f in term), start=F(1))


class Experiments(unittest.TestCase):
    def test_resolution_of_known_plans(self):
        for names, gens, R in TABLE:
            plan = fractional_plan(names, gens)
            self.assertEqual(len(plan), 2 ** (len(names) - len(gens)))
            c = experiment_certificate(names, plan, 1, resolution=True)
            self.assertEqual(c["resolution"], R, names)
            with self.assertRaises(ExperimentConfused):
                experiment_certificate(names, plan, 1, resolution=R + 1)
            # main effects clear of two-factor interactions from resolution IV, not with III
            if R > 3:
                experiment_certificate(names, plan, 1, clear=[(1, 2)])
            else:
                with self.assertRaises(ExperimentConfused) as e:
                    experiment_certificate(names, plan, 1, clear=[(1, 2)])
                self.assertEqual(abs(e.exception.times), 1)

    def test_estimates_are_what_the_certificate_says(self):
        """Values from random sizes of all the terms: the estimate is the effect plus the
        aliases."""
        rng = random.Random(1)
        for _ in range(60):
            k = rng.randint(1, 4)
            names = "ABCD"[:k]
            plan = [[rng.choice([-1, 0, 1, F(1, 2)]) for _ in names]
                    for _ in range(rng.randint(1, 9))]
            every = [list(t) for r in range(4) for t in
                     itertools.combinations_with_replacement(names, r)]
            rng.shuffle(every)
            p = rng.randint(1, min(5, len(every)))
            c = experiment_certificate(names, plan, every[:p], every[p:p + 6], require=False)
            size = {tuple(t): F(rng.randint(-5, 5)) for t in every[:p + 6]}
            y = [sum(v * value(c, t, x) for t, v in size.items()) for x in plan]
            for e, (t, v) in zip(c["model"], estimate_effects(c, y)):
                self.assertEqual(e["effect"], t)
                if e.get("estimable") is False:
                    self.assertIsNone(v)
                    continue
                also = sum(read_fraction(a["times"]) * size[tuple(a["term"])]
                           for a in e.get("aliases", []))
                self.assertEqual(v, size[tuple(t)] + also)

    def test_not_estimable(self):
        with self.assertRaises(ExperimentConfused) as e:
            experiment_certificate("AB", [[-1, 1], [1, -1]], 1)
        self.assertIn("in every test, A = -1 B", str(e.exception))
        c = experiment_certificate("AB", [[-1, 1], [1, -1]], 1, require=False)
        self.assertEqual([e.get("estimable") for e in c["model"]], [None, False, False])

    def test_full_plan(self):
        c = experiment_certificate("ABC", factorial_plan(3), 3)
        self.assertEqual({e["variance"] for e in c["model"]}, {0.125})
        self.assertFalse(any("aliases" in e for e in c["model"]))
        with self.assertRaises(ExperimentConfused):
            experiment_certificate("ABC", factorial_plan(3), 1, resolution=True)

    def test_signs_and_errors(self):
        plan = fractional_plan("ABC", {"C": ["-", "A", "B"]})
        c = experiment_certificate("ABC", plan, 1, 2)
        self.assertEqual(c["model"][3]["aliases"], [{"term": ["A", "B"], "times": -1}])
        with self.assertRaises(ValueError):
            fractional_plan("ABC", {"C": ["A", "D"]})
        with self.assertRaises(ValueError):
            experiment_certificate("AB", [[1]], 1)
        with self.assertRaises(ValueError):
            experiment_certificate("A", [[0], [1]], 1, resolution=2)


if __name__ == "__main__":
    unittest.main()
