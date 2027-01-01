"""Sobol' indices of polynomial models."""

import unittest

from englib_cert import check, sobol_certificate

# x + y z on the unit ranges [0, 1]: the variance is 1/12 + 7/144 = 19/144
UNIT = [("x", 0, 1), ("y", 0, 1), ("z", 0, 1)]
MODEL = [(1, [1, 0, 0]), (1, [0, 1, 1])]


def result(*indices, model=MODEL, inputs=UNIT):
    return check([sobol_certificate(inputs, model, list(indices))])[0]


class Sobol(unittest.TestCase):
    def test_exact_indices(self):
        # first: x 12/19, y 3/19; total: y 4/19 (with the interaction with z)
        self.assertEqual(result(("x", "12/19", "12/19")).verdict, "sensitivity-bounded")
        self.assertTrue(result(("y", "3/19", "4/19"), ("z", "3/19", "4/19")).ok)

    def test_claims_beyond_the_indices_are_refused(self):
        self.assertIn("first-order", result(("y", "0.16", None)).error)
        self.assertIn("total", result(("y", None, "0.2")).error)

    def test_a_constant_model_is_refused(self):
        self.assertIn("variance is 0", result(("x", None, 1), model=[(3, [0, 0, 0])]).error)

    def test_an_empty_range_is_refused(self):
        self.assertFalse(result(("x", None, 1), inputs=[("x", 1, 1), UNIT[1], UNIT[2]]).ok)


if __name__ == "__main__":
    unittest.main()
