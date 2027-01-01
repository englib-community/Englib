"""Ranges forced by linear limits."""

import copy
import unittest
from fractions import Fraction

from englib_cert import check, linear_range_certificate

UNKNOWNS = ["a", "b"]
ROWS = [("a", {"a": 1}, 995, 1005), ("b", {"b": 1}, 1995, 2005),
        ("overall", {"a": 1, "b": 1}, 2990, 3000)]


def certificate(ranges=("overall",), rows=ROWS):
    return linear_range_certificate(unknowns=UNKNOWNS, rows=rows, ranges=list(ranges))


def result(cert):
    return check([cert])[0]


def changed(**claim):
    cert = copy.deepcopy(certificate())
    cert["ranges"][0].update(claim)
    return cert


class LinearRange(unittest.TestCase):
    def test_the_other_measures_force_a_range(self):
        cert = certificate()
        claim = cert["ranges"][0]
        self.assertEqual((Fraction(claim["low"]), Fraction(claim["high"])), (2990, 3010))
        self.assertEqual(result(cert).verdict, "range-bounded")

    def test_an_expression_uses_every_row(self):
        claim = certificate([{"a": 1}])["ranges"][0]
        # a within its own limits, and overall - b between 985 and 1005
        self.assertEqual((Fraction(claim["low"]), Fraction(claim["high"])), (995, 1005))

    def test_a_narrower_range_is_refused(self):
        self.assertIn("upper bound 3010", result(changed(high="3005")).error)
        self.assertIn("lower bound 2990", result(changed(low="2995")).error)

    def test_the_measure_left_out_cannot_prove_itself(self):
        self.assertIn("leaves out", result(changed(highFrom=[[2, "1"]], high="3000")).error)

    def test_multipliers_must_add_up(self):
        self.assertIn("do not add up", result(changed(highFrom=[[0, "1"]])).error)
        self.assertIn("no row 9", result(changed(highFrom=[[9, "1"]])).error)

    def test_the_point_must_meet_every_row(self):
        cert = certificate()
        cert["point"][0] = "0"
        self.assertIn('"a"', result(cert).error)

    def test_the_producer_names_conflicts_and_missing_measures(self):
        conflict = ROWS[:2] + [("overall", {"a": 1, "b": 1}, 3100, 3110)]
        with self.assertRaisesRegex(ValueError, "a, b, overall"):
            certificate([{"a": 1}], conflict)
        with self.assertRaisesRegex(ValueError, "nothing limits"):
            certificate([{"b": 1}], ROWS[:1])

    def test_a_network_with_many_rows(self):
        names = [f"p{i}" for i in range(31)]
        rows = [("origin", {"p0": 1}, 0, 0)]
        rows += [(f"m{i}", {f"p{i + 1}": 1, f"p{i}": -1}, 998, 1002) for i in range(30)]
        rows += [(f"n{i}", {f"p{i + 2}": 1, f"p{i}": -1}, 1999, 2001) for i in range(29)]
        cert = linear_range_certificate(unknowns=names, rows=rows, ranges=["m7", {"p30": 1}])
        self.assertTrue(result(cert).ok)
        claim = cert["ranges"][0]
        self.assertEqual((Fraction(claim["low"]), Fraction(claim["high"])), (997, 1003))


if __name__ == "__main__":
    unittest.main()
