"""Probability of passing a limit from ranges with probabilities."""

import copy
import unittest
from fractions import Fraction

from englib_cert import check, exceedance_probability_certificate, inp

RANGES = [(0, 1, "0.9"), (1, 3, "0.1")]
INPUTS = [("a", RANGES), ("b", RANGES)]


def certificate(independent=True, high=5, **more):
    return exceedance_probability_certificate(formula=inp(0) + inp(1), inputs=INPUTS,
                                              high=high, independent=independent, **more)


def result(cert):
    return check([cert])[0]


def bound(cert):
    return Fraction(str(cert["atMost"]))


class Exceedance(unittest.TestCase):
    def test_independent_is_the_product(self):
        cert = certificate()
        self.assertEqual(bound(cert), Fraction(1, 100))
        self.assertEqual(result(cert).verdict, "probability-bounded")

    def test_any_dependence_is_the_smaller_marginal(self):
        cert = certificate(False)
        self.assertEqual(bound(cert), Fraction(1, 10))
        self.assertTrue(result(cert).ok)

    def test_either_may_push_over(self):
        self.assertEqual(bound(certificate(high=3)), Fraction(19, 100))
        self.assertEqual(bound(certificate(False, high=3)), Fraction(1, 5))

    def test_three_inputs(self):
        cert = exceedance_probability_certificate(
            formula=inp(0) * inp(1) - inp(2), high=0, independent=False,
            inputs=[("a", RANGES), ("b", RANGES), ("c", [(2, 4, 1)])])
        # the product passes 2 to 4 as soon as one factor is high
        self.assertEqual(bound(cert), Fraction(1, 5))
        self.assertTrue(result(cert).ok)

    def test_claims_that_do_not_hold_are_refused(self):
        self.assertIn("not at most", result(certificate(at_most="0.001")).error)
        cert = copy.deepcopy(certificate(False))
        cert["potentials"] = [["0", "0"], ["0", "0"]]
        self.assertIn("less than 1", result(cert).error)
        cert["potentials"] = [["0", "-1"], ["0", "2"]]
        self.assertIn("negative", result(cert).error)
        del cert["potentials"]
        self.assertIn("needed without independence", result(cert).error)
        cert = copy.deepcopy(certificate())
        cert["inputs"][0]["ranges"][0]["mass"] = "1/2"
        self.assertIn("add up to 1", result(cert).error)


if __name__ == "__main__":
    unittest.main()
