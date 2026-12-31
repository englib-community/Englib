"""Tests of ``benchmarks/solver-results``: the judging rules, and that its table is up to date with
its results (pure Python, no checker needed)."""

import importlib.util
import json
import unittest
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parents[2] / "benchmarks" / "solver-results"
spec = importlib.util.spec_from_file_location("solver_benchmark", HERE / "evaluate.py")
evaluate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(evaluate)


class Judge(unittest.TestCase):
    def test_three_verdicts(self):
        lo, hi = F(995, 10), F(1005, 10)
        self.assertEqual(evaluate.judge(100.0, lo, hi)[0], "proved right")
        self.assertEqual(evaluate.judge(100.8, lo, hi)[0], "not decided")
        self.assertEqual(evaluate.judge(102.0, lo, hi)[0], "proved wrong")
        self.assertEqual(evaluate.judge(98.0, lo, hi)[0], "proved wrong")

    def test_right_for_every_value_of_the_range(self):
        # 1 % of the lower end, not of the reported number
        self.assertEqual(evaluate.judge(101.0, F(100), F(100))[0], "proved right")
        self.assertEqual(evaluate.judge(101.001, F(100), F(100))[0], "proved wrong")

    def test_grid_study(self):
        # errors 0.16, 0.04, 0.01: order 2
        good, why = evaluate.grid_study([4, 2, 1], [10.16, 10.04, 10.01])
        self.assertTrue(good)
        self.assertIn("order 2.00", why)
        self.assertFalse(evaluate.grid_study([4, 2, 1], [10.0, 10.2, 10.1])[0])
        self.assertFalse(evaluate.grid_study([4, 2, 1], [10.0, 10.1, 10.3])[0])


class Table(unittest.TestCase):
    def test_table_matches_results(self):
        rows = json.loads((HERE / "table.json").read_text())
        known = json.loads((HERE / "results" / "reported.json").read_text())
        self.assertEqual([r["solver"] for r in rows], list(known))
        for r in rows:
            data = known[r["solver"]]
            self.assertEqual(r["reported"], data["reported"][-1])
            self.assertEqual(r["usualWhy"], evaluate.grid_study(data["steps"], data["reported"])[1])
        self.assertIn(evaluate.table(rows), (HERE / "README.md").read_text())


if __name__ == "__main__":
    unittest.main()
