"""Limits that measured distances put on other distances."""

import copy
import unittest
from fractions import Fraction

from englib_cert import check, distance_network_certificate

CORNERS = [("A", [0, 0], [0, 0]), ("B", [4000, 0], [30, 0]),
           ("C", [4000, 3000], [30, 30]), ("D", [0, 3000], [30, 30])]
SIDES = [("AB", "A", "B", 3999, 4001), ("BC", "B", "C", 2999, 3001),
         ("CD", "C", "D", 3999, 4001), ("DA", "D", "A", 2999, 3001),
         ("AC", "A", "C", 4999, 5001)]


def certificate(distances=SIDES, **more):
    args = dict(points=CORNERS, ranges=[("B", "D")])
    args.update(more)
    return distance_network_certificate(distances=distances, **args)


def result(cert):
    return check([cert])[0]


def limits(cert):
    found = cert["ranges"][0]
    return Fraction(str(found["low"])), Fraction(str(found["high"]))


class DistanceNetwork(unittest.TestCase):
    def test_the_other_diagonal(self):
        cert = certificate()
        low, high = limits(cert)
        self.assertTrue(4990 < low < 5000 < high < 5010)
        self.assertEqual(result(cert).verdict, "distances-bounded")

    def test_rounds_narrow(self):
        low, high = limits(certificate())
        cert = certificate(rounds=1)
        narrow_low, narrow_high = limits(cert)
        self.assertTrue(low <= narrow_low and narrow_high <= high)
        self.assertTrue(result(cert).ok)

    def test_no_shape_fits(self):
        cert = certificate(SIDES + [("BD", "B", "D", 5029, 5031)])
        self.assertIn("conflict", cert)
        self.assertEqual(result(cert).verdict, "limits-in-conflict")

    def test_three_dimensions(self):
        points = [("o", [0, 0, 0], [0, 0, 0]), ("x", [3000, 0, 0], [10, 0, 0]),
                  ("z", [0, 0, 4000], [10, 0, 10])]
        cert = distance_network_certificate(
            points=points, dimension=3, ranges=[("x", "z")],
            distances=[("ox", "o", "x", 2999, 3001), ("oz", "o", "z", 3999, 4001)])
        self.assertTrue(result(cert).ok)

    def test_claims_that_do_not_hold_are_refused(self):
        cert = copy.deepcopy(certificate())
        cert["ranges"][0]["low"] = "5000"
        self.assertIn("does not follow", result(cert).error)
        cert = copy.deepcopy(certificate())
        cert["ranges"][0]["lowFrom"] = [[9, "1"]]
        self.assertIn("no distance 9", result(cert).error)
        cert = copy.deepcopy(certificate())
        del cert["ranges"]
        self.assertIn("ranges or a conflict", result(cert).error)
        cert["conflict"] = [[0, "1"]]
        self.assertIn("cannot all hold", result(cert).error)


if __name__ == "__main__":
    unittest.main()
