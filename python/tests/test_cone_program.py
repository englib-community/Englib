"""Bounds of cone programs."""

import unittest

from englib_cert import check, cone_program_certificate

# the largest eigenvalue of [[2, 1], [1, 2]] is 3: minimise -<A, X> with trace X = 1
EIGEN = dict(cones=[("psd", 2)], cost=[-2, -1, -1, -2], rows=[({0: 1, 3: 1}, 1)])
HALF = [0.5, 0.5, 0.5, 0.5]


def result(**kw):
    return check([cone_program_certificate(**kw)])[0]


class ConeProgram(unittest.TestCase):
    def test_both_bounds_of_a_semidefinite_program(self):
        self.assertEqual(result(**EIGEN, dual=[-3], point=HALF).verdict, "optimum-bounded")

    def test_a_dual_point_outside_the_cone_is_refused(self):
        self.assertIn("outside cone", result(**EIGEN, dual=["-2.9"]).error)

    def test_a_point_off_the_equations_is_refused(self):
        self.assertIn("equation", result(**EIGEN, point=[1, 1, 1, 1]).error)

    def test_a_matrix_that_is_not_semidefinite_is_refused(self):
        self.assertFalse(result(**EIGEN, point=[0.5, 1, 1, 0.5]).ok)

    def test_a_zero_pivot_with_a_nonzero_column_is_refused(self):
        self.assertFalse(result(cones=[("psd", 2)], cost=[0, 1, 1, 0], rows=[], dual=[]).ok)

    def test_second_order_cone(self):
        # minimise t with (t, 3, 4) in the cone: the optimum is 5
        program = dict(cones=[("soc", 3)], cost=[1, 0, 0], rows=[({1: 1}, 3), ({2: 1}, 4)])
        self.assertTrue(result(**program, dual=["0.6", "0.8"], point=[5, 3, 4]).ok)
        self.assertFalse(result(**program, dual=["0.6", "0.9"]).ok)
        self.assertFalse(result(**program, point=["4.9", 3, 4]).ok)

    def test_infeasibility(self):
        program = dict(cones=[("nonneg", 2)], cost=[1, 1], rows=[({0: 1, 1: 1}, -1)])
        self.assertEqual(result(**program, ray=[-1]).verdict, "infeasible")
        self.assertFalse(result(**program, ray=[1]).ok)


if __name__ == "__main__":
    unittest.main()
