"""Weighted least-squares adjustment."""

import copy
import unittest
from fractions import Fraction

from englib_cert import check, least_squares_certificate

# two readings of one length: 1000 and 1002, each to 1
PAIR = [("first", {"a": 1}, 1000, 1), ("second", {"a": 1}, 1002, 1)]


def certificate(rows=PAIR, unknowns=("a",), **more):
    args = dict(variances=[{"a": 1}])
    args.update(more)
    return least_squares_certificate(unknowns=list(unknowns), rows=rows, **args)


def result(cert):
    return check([cert])[0]


def changed(**entries):
    cert = copy.deepcopy(certificate(fit=2))
    cert.update(entries)
    return cert


class LeastSquares(unittest.TestCase):
    def test_the_mean_and_its_variance(self):
        cert = certificate()
        self.assertAlmostEqual(float(Fraction(cert["x"][0])), 1001, places=9)
        self.assertAlmostEqual(float(Fraction(cert["variances"][0]["atMost"])), 0.5, places=6)
        self.assertEqual(result(cert).verdict, "adjustment-bounded")

    def test_weights_follow_the_uncertainties(self):
        cert = certificate([("fine", {"a": 1}, 1000, 1), ("coarse", {"a": 1}, 1005, 2)])
        self.assertEqual([r["weight"] for r in cert["rows"]], [4, 1])
        self.assertAlmostEqual(float(Fraction(cert["x"][0])), 1001, places=9)

    def test_claims_that_do_not_hold_are_refused(self):
        self.assertIn("tolerance", result(changed(x=["1000"])).error)
        self.assertIn("variance", result(changed(variances=[
            dict(certificate()["variances"][0], atMost="2/5")])).error)
        self.assertIn('"first"', result(changed(fit="1/2")).error)
        self.assertIn("stiff", result(changed(mu="10")).error)
        self.assertIn("unit", result(changed(unit="0")).error)

    def test_unfixed_unknowns_are_named(self):
        with self.assertRaisesRegex(ValueError, "no measure involves b"):
            certificate(unknowns=("a", "b"))
        with self.assertRaisesRegex(ValueError, "do not fix"):
            certificate([("step", {"b": 1, "a": -1}, 5, 1)], ("a", "b"))

    def test_a_chain_of_measures(self):
        names = [f"p{i}" for i in range(31)]
        rows = [("origin", {"p0": 1}, 0, 1)]
        rows += [(f"m{i}", {f"p{i + 1}": 1, f"p{i}": -1}, 1000 + i % 3, 2) for i in range(30)]
        cert = least_squares_certificate(unknowns=names, rows=rows, variances=[{"p30": 1}], fit=3)
        self.assertTrue(result(cert).ok)
        # without redundancy the variance adds up: 1 + 30 * 4
        self.assertAlmostEqual(float(Fraction(cert["variances"][0]["atMost"])), 121, places=4)


if __name__ == "__main__":
    unittest.main()
