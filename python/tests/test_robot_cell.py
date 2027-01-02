import math
import random
import unittest
from fractions import Fraction as F
from importlib.util import find_spec

from englib_cert import (RobotTooNear, check, delay_errors, robot_at, robot_clearance_certificate,
                         same_clock)

ROD = {"joints": ["turn"], "frames": [{"name": "arm", "moves": [("hinge", "z", "turn")]}],
       "bodies": [{"name": "rod", "frame": "arm", "points": [[0, 0, 0], [1, 0, 0]],
                   "radius": 0.05}]}


def value(p, s):
    return sum(float(c) * s ** i for i, c in enumerate(p))


def at(motion, t):
    """The values of the joints at a time; still before the start and after the end."""
    t = max(t, 0)
    for piece, time in zip(motion["pieces"], motion["times"]):
        if t <= time:
            return [value(p, t / float(time)) for p in piece]
        t -= float(time)
    return [value(p, 1) for p in motion["pieces"][-1]]


class SameClockTest(unittest.TestCase):
    A = {"pieces": [[[0, 1, 2]], [[3, 0, -1]]], "times": [1, F(1, 2)]}
    B = {"pieces": [[[5], [0, 0, 0, 1]], [[5, -2], [1]]], "times": [F(7, 10), 2]}

    def test_same_values(self):
        both = same_clock(self.A, self.B)
        self.assertEqual(both["times"], [F(7, 10), F(3, 10), F(1, 2), F(6, 5)])
        for i in range(28):
            t = i / 10
            for x, y in zip(at(both, t), at(self.A, t) + at(self.B, t)):
                self.assertAlmostEqual(x, y)

    def test_delay(self):
        errors = delay_errors(self.B, 0.1)
        # the speeds are at most 2 / 2 and 3 / 0.7
        self.assertAlmostEqual(float(errors[0]), 0.1, places=5)
        self.assertAlmostEqual(float(errors[1]), 0.3 / 0.7, places=5)
        for i in range(271):
            for x, y, e in zip(at(self.B, i / 100), at(self.B, i / 100 + 0.1), errors):
                self.assertLessEqual(abs(x - y), e + 1e-9)
        with self.assertRaises(ValueError):
            delay_errors({"pieces": [[[0]], [[1]]], "times": [1, 1]}, 1)


@unittest.skipUnless(find_spec("scipy"), "needs numpy and scipy")
class RobotCellTest(unittest.TestCase):
    """Two rods that turn in the same plane, 1.5 apart: one swings in when the other has left."""

    LEFT, RIGHT = robot_at(ROD, "left"), robot_at(ROD, "right", [("shift", [1.5, 0, 0]),
                                                                 ("turn", "z", math.pi)])
    PLAN = same_clock({"pieces": [[[0, 1.5]], [[1.5]]], "times": [1, 2]},
                      {"pieces": [[["-3/2"]], [[-1.5, "3/2"]]], "times": [1.2, 1]})

    def certificate(self, **more):
        return robot_clearance_certificate(
            joints=self.LEFT["joints"] + self.RIGHT["joints"], pieces=self.PLAN["pieces"],
            frames=self.LEFT["frames"] + self.RIGHT["frames"],
            bodies=self.LEFT["bodies"] + self.RIGHT["bodies"], clearance=0.02, **more)

    def near(self, q):
        """The distance of the two rods, by points along them."""
        ends = []
        for base, turn in ((0, q[0]), (1.5, math.pi + q[1])):
            ends.append([(base + k / 50 * math.cos(turn), k / 50 * math.sin(turn))
                         for k in range(51)])
        return min(math.dist(a, b) for a in ends[0] for b in ends[1]) - 0.1

    def test_every_motion_within_the_errors(self):
        errors = [0.1, 0.15]
        cert = self.certificate(joint_errors=errors)
        self.assertTrue(check([cert])[0].ok)
        draw = random.Random(1)
        for _ in range(300):
            q = at(self.PLAN, draw.uniform(0, 3))
            q = [v + draw.choice([-e, e]) for v, e in zip(q, errors)]
            self.assertGreaterEqual(self.near(q), 0.02)

    def test_late(self):
        self.assertTrue(check([self.certificate()])[0].ok)
        with self.assertRaisesRegex(RobotTooNear, "can be|can overlap"):
            self.certificate(joint_errors=delay_errors(self.PLAN, 0.7))
        cert = self.certificate()
        cert["jointErrors"] = ["1", "1"]
        self.assertIn("left rod", check([cert])[0].error)
        for wrong, why in ((["1/10"], "one for each"), (["-1/10", 0], "negative")):
            cert["jointErrors"] = wrong
            self.assertIn(why, check([cert])[0].error)


if __name__ == "__main__":
    unittest.main()
