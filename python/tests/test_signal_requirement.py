"""Requirements with times on recorded signals."""

import unittest
from fractions import Fraction

from englib_cert import check, signal_requirement_certificate


def at_least(signal, value):
    return {"op": "atLeast", "signal": signal, "value": value}


def window(op, a, b, of):
    return {"op": op, "from": a, "to": b, "of": of}


def verdict(values, requirement, times=None, **more):
    times = list(range(len(values))) if times is None else times
    result = check([signal_requirement_certificate(times, {"x": values}, requirement, **more)])[0]
    return result.verdict if result.ok else None


HOLDS, VIOLATED = "requirement-holds", "requirement-violated"


class SignalRequirement(unittest.TestCase):
    def test_always_and_eventually(self):
        x = [1, 2, 3, 0]
        self.assertEqual(verdict(x, window("always", 0, 2, at_least("x", 1))), HOLDS)
        self.assertEqual(verdict(x, window("always", 0, 3, at_least("x", 1))), VIOLATED)
        self.assertEqual(verdict(x, window("eventually", 1, 2, at_least("x", 3))), HOLDS)
        self.assertEqual(verdict(x, window("eventually", 0, 3, at_least("x", 4))), VIOLATED)

    def test_a_window_beyond_the_record_is_not_decided(self):
        x = [1, 1]
        self.assertIsNone(verdict(x, window("always", 0, 5, at_least("x", 1))))
        self.assertIsNone(verdict(x, window("eventually", 0, 5, at_least("x", 2))))

    def test_until(self):
        until = {"op": "until", "from": 0, "to": 3, "hold": at_least("x", 1),
                 "reach": at_least("x", 5)}
        self.assertEqual(verdict([1, 2, 5, 0], until), HOLDS)
        self.assertEqual(verdict([1, 0, 5, 0], until), VIOLATED)
        self.assertEqual(verdict([1, 2, 3, 2], until), VIOLATED)

    def test_between_samples(self):
        """Two samples above the limit do not show that the signal stayed above it."""
        always = window("always", 0, 2, at_least("x", 1))
        self.assertEqual(verdict([2, 2, 2], always), HOLDS)
        self.assertEqual(verdict([2, 2, 2], always, rates={"x": 1}), HOLDS)
        self.assertIsNone(verdict([2, 2, 2], always, rates={"x": 3}))

    def test_margin(self):
        always = window("always", 0, 1, at_least("x", 1))
        self.assertEqual(verdict([2, 2], always, margin=1), HOLDS)
        self.assertIsNone(verdict([2, 2], always, margin=2))

    def test_a_signal_faster_than_its_rate_is_refused(self):
        cert = signal_requirement_certificate([0, 1], {"x": [0, 5]}, at_least("x", 0),
                                              rates={"x": 1})
        self.assertIn("rate", check([cert])[0].error)

    def test_long_record(self):
        n = 20000
        requirement = window("always", 0, n // 2,
                             window("eventually", 0, 10, at_least("x", 1)))
        x = [Fraction(int(k % 10 == 0)) for k in range(n)]
        self.assertEqual(verdict(x, requirement), HOLDS)


if __name__ == "__main__":
    unittest.main()
