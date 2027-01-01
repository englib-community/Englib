"""Bounds on a mean from samples (Hoeffding)."""

import unittest
from fractions import Fraction

from englib_cert import check, sample_mean_bound_certificate

# 200 samples of a quantity in [0, 1] with average 3/8
SAMPLES = ["0.25", "0.5"] * 100


def certificate(**changes):
    args = dict(samples=SAMPLES, low=0, high=1, risk="0.05")
    args.update(changes)
    return sample_mean_bound_certificate(**args)


def result(cert):
    return check([cert])[0]


class SampleMeanBound(unittest.TestCase):
    def test_both_sides(self):
        # t = sqrt(ln 20 / 400) = 0.0865...
        upper, lower = certificate(), certificate(side="lower")
        self.assertAlmostEqual(float(Fraction(upper["bound"])), 0.375 + 0.0866, delta=2e-4)
        self.assertAlmostEqual(float(Fraction(lower["bound"])), 0.375 - 0.0866, delta=2e-4)
        self.assertEqual(result(upper).verdict, "mean-bounded")
        self.assertEqual(result(lower).verdict, "mean-bounded")

    def test_a_bound_too_close_is_refused(self):
        self.assertIn("do not show", result(certificate(bound="0.46")).error)
        self.assertIn("do not show", result(certificate(side="lower", bound="0.29")).error)
        self.assertIn("not below", result(certificate(bound="0.375")).error)
        self.assertIn("not above", result(certificate(side="lower", bound="0.4")).error)

    def test_limits_and_risk(self):
        cert = certificate()
        self.assertIn("outside", result(dict(cert, high="2/5")).error)
        self.assertIn("risk", result(dict(cert, risk="1")).error)
        self.assertIn("none", result(dict(cert, samples=[])).error)
        self.assertIn("low", result(dict(cert, low="1", high="1")).error)
        with self.assertRaises(ValueError):
            certificate(samples=["2"])

    def test_few_samples_show_no_useful_bound_below_the_limit(self):
        self.assertFalse(result(certificate(samples=SAMPLES[:2], bound="0.99")).ok)


if __name__ == "__main__":
    unittest.main()
