"""Barrier certificates."""

import unittest
from fractions import Fraction

from englib_cert import barrier_certificate, check


def disc(x, y, radius):
    """The disc as one polynomial that is nonnegative inside it."""
    x, y, r = Fraction(x), Fraction(y), Fraction(radius)
    return [{(0, 0): r * r - x * x - y * y, (1, 0): 2 * x, (0, 1): 2 * y,
             (2, 0): -1, (0, 2): -1}]


SPIRAL = [{(1, 0): -1, (0, 1): 1}, {(1, 0): -1, (0, 1): -1}]


class Barrier(unittest.TestCase):
    def accepted(self, **problem):
        cert = barrier_certificate(**problem)
        result = check([cert])[0]
        self.assertTrue(result.ok, result.error)
        return cert

    def test_continuous(self):
        self.accepted(f=SPIRAL, initial=[disc(0, 0, 1), disc("1/2", 0, "1/2")],
                      unsafe=[disc(3, 0, 1)])

    def test_discrete(self):
        half = Fraction(1, 2)
        cert = self.accepted(f=[{(1, 0): half, (0, 1): half}, {(1, 0): -half, (0, 1): half}],
                             initial=[disc(0, 0, 1)], unsafe=[disc(3, 3, 1), disc(-3, 0, 1)],
                             discrete=True)
        self.assertTrue(cert["discrete"])

    def test_an_unsafe_set_that_is_reached_gives_none(self):
        with self.assertRaisesRegex(ValueError, "no barrier certificate"):
            barrier_certificate(SPIRAL, [disc(0, 0, 1)], [disc(1, 0, "1/2")])

    def test_a_changed_barrier_is_refused(self):
        cert = barrier_certificate(SPIRAL, [disc(0, 0, 1)], [disc(3, 0, 1)])
        cert["B"] = cert["B"][:-1]
        self.assertFalse(check([cert])[0].ok)


if __name__ == "__main__":
    unittest.main()
