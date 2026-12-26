"""Tests of the ``smoothing-radius`` producer and of the binomial tail in integers (no checker)."""

import sys
import unittest
from fractions import Fraction as F
from pathlib import Path
from statistics import NormalDist

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (binomial_cdf, error_rate_bound_certificate,  # noqa: E402
                         failure_probability_bound, normal_cdf_upper, smoothing_counts,
                         smoothing_radius_certificate)
from englib_cert.failure_probability_bound import _cdf_up  # noqa: E402

try:
    import numpy as np
except ImportError:
    np = None


class Smoothing(unittest.TestCase):
    def test_tail(self):
        for n, k, p in ((30, 4, F(1, 7)), (500, 0, F(1, 100)), (800, 90, F(1, 9)), (9, 9, F(1, 2))):
            exact, up = binomial_cdf(n, k, p), _cdf_up(n, k, p)
            self.assertTrue(exact <= up <= exact * (1 + F(1, 10 ** 12)))

    def test_bound_is_the_least(self):
        for n, k in ((20, 0), (500, 7), (59, 0), (10, 9), (3, 1)):
            b = failure_probability_bound(n, k, F(1, 20))
            self.assertLessEqual(binomial_cdf(n, k, b), F(1, 20))
            self.assertGreater(binomial_cdf(n, k, b - F(1, 10000)), F(1, 20))
        with self.assertRaises(ValueError):
            failure_probability_bound(5, 5, F(1, 20))
        c = error_rate_bound_certificate(items=50000, errors=1000, risk=F(1, 20))
        self.assertTrue(0.0205 < float(F(str(c["bound"]))) < 0.0215)

    def test_normal(self):
        for c in (0, F(1, 2), 1, F(5, 2), 4):
            v = NormalDist().cdf(float(c))
            self.assertTrue(v - 1e-12 <= float(normal_cdf_upper(c)) <= v + 3e-5)

    def test_radius(self):
        c = smoothing_radius_certificate(samples=10000, hits=9700, sigma=F(1, 2), risk=F(1, 1000))
        r, b = float(F(str(c["radius"]))), float(F(str(c["bound"])))
        best = 0.5 * NormalDist().inv_cdf(1 - b)
        self.assertTrue(best - 2e-3 < r <= best)
        for hits in (5000, 5100):
            with self.assertRaisesRegex(ValueError, "no radius"):
                smoothing_radius_certificate(samples=10000, hits=hits, sigma=1, risk=F(1, 1000))

    @unittest.skipIf(np is None, "numpy is not installed")
    def test_half_space(self):
        """For a half-space the radius is the distance to its edge: the claim cannot exceed it."""
        def classify(x):
            return (x[:, 0] > 0).astype(int)

        x = np.array([0.8] + [0.0] * 9)
        counts = smoothing_counts(classify, x, 1.0, 20000, seed=4)
        c = smoothing_radius_certificate(samples=20000, hits=counts[1], sigma=1, risk=F(1, 1000))
        self.assertTrue(0.7 < float(F(str(c["radius"]))) < 0.8)


if __name__ == "__main__":
    unittest.main()
