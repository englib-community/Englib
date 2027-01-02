import unittest
from fractions import Fraction

from englib_cert import channel_group, check, demand_failure_certificate


def result(cert):
    return check([cert])[0]


def group(channels, needed, **numbers):
    numbers.setdefault("undetected", "1/1000000")
    return channel_group("g", channels, needed, test_interval=10000, **numbers)


class DemandFailureTest(unittest.TestCase):
    def test_textbook_averages(self):
        x = Fraction(1, 100)  # rate times interval
        for channels, needed, expected in ((1, 1, x / 2), (2, 1, x**2 / 3), (3, 2, x**2),
                                           (3, 1, x**3 / 4), (2, 2, x)):
            cert = demand_failure_certificate([group(channels, needed)])
            self.assertEqual(Fraction(str(cert["atMost"])), expected)
            self.assertEqual(result(cert).verdict, "probability-bounded")

    def test_common_cause_adds(self):
        cert = demand_failure_certificate([group(2, 1, beta="0.1")])
        self.assertEqual(Fraction(str(cert["atMost"])),
                         Fraction(9, 1000) ** 2 / 3 + Fraction(1, 2000))
        self.assertTrue(result(cert).ok)

    def test_below_the_bound_is_refused(self):
        cert = demand_failure_certificate([group(1, 1)], at_most="0.004")
        self.assertFalse(result(cert).ok)

    def test_above_the_target(self):
        cert = demand_failure_certificate([group(1, 1), group(3, 2)], more_than="0.004")
        self.assertEqual(result(cert).verdict, "probability-too-high")
        cert["moreThan"] = "1/200"
        self.assertFalse(result(cert).ok)

    def test_nonsense_is_refused(self):
        for bad in ({"needed": 3}, {"beta": 2}, {"undetected": "-1"}, {"channels": 33}):
            cert = demand_failure_certificate([group(2, 1)])
            cert["groups"][0].update(bad)
            self.assertFalse(result(cert).ok, bad)


if __name__ == "__main__":
    unittest.main()
