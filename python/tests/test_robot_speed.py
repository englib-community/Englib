import copy
import random
import unittest
from importlib.util import find_spec

from englib_cert import RobotTooFast, check, robot_speed_certificate, tool_points

FRAMES = [{"name": "tool", "moves": [
    ("hinge", "z", "a"), ("shift", [0.4, 0, 0.1]), ("turn", "x", 0.7), ("slide", "y", "s"),
    ("hinge", "x", "b"), ("shift", [0, 0.1, 0.2]), ("hinge", "y", "c")]}]
JOINTS = ["a", "s", "b", "c"]
TIP = {"name": "tip", "frame": "tool", "at": [0.05, 0, 0.1]}


def path(rng):
    return [[[rng.uniform(-2, 2) for _ in range(4)] for _ in JOINTS]]


def fastest(pieces, time, steps=4000):
    """The largest speed of the tip, from positions very near in time."""
    import numpy as np
    t = np.linspace(0, 1, steps + 1)
    at = np.stack([sum(c * t ** i for i, c in enumerate(p)) for p in pieces[0]], axis=1)
    p = np.array(tool_points(joints=JOINTS, frames=FRAMES, points=[TIP], poses=at.tolist()))[:, 0]
    return float(np.linalg.norm(np.diff(p, axis=0), axis=1).max() * steps / time)


def certificate(pieces, time, **limits):
    return robot_speed_certificate(joints=JOINTS, frames=FRAMES, pieces=pieces, times=[time],
                                   **limits)


@unittest.skipUnless(find_spec("numpy"), "needs numpy")
class RobotSpeedTest(unittest.TestCase):
    def test_limit_beside_the_true_speed(self):
        """Random motions with every sort of move: 2 % above the true speed is proved, a limit 2 %
        below it is refused by the search and by the checker."""
        rng = random.Random(5)
        certs, wrong = [], []
        for _ in range(4):
            pieces, time = path(rng), rng.choice((0.5, 3))
            top = fastest(pieces, time)
            certs.append(certificate(pieces, time, points=[{**TIP, "speed": 1.02 * top}]))
            wrong.append(copy.deepcopy(certs[-1]))
            wrong[-1]["points"][0]["speed"] = f"{round(0.98 * top * 1000)}/1000"
            with self.assertRaises(RobotTooFast):
                certificate(pieces, time, points=[{**TIP, "speed": 0.98 * top}])
        results = check(certs + wrong)
        for r in results[:4]:
            self.assertEqual(r.verdict, "speed-within-limits", r.error)
        for r in results[4:]:
            self.assertIn('"tip" may move at', r.error)

    def test_joints(self):
        # q = t² - t³ in a piece of 2 s: speeds up to 1/6, accelerations up to 1 per s²
        pieces = [[[0, 0, 1, -1], [0], [0], [0]]]
        good = certificate(pieces, 2, joint_speeds=[0.51] * 4, joint_accelerations=[1.01] * 4)
        slow, weak = copy.deepcopy(good), copy.deepcopy(good)
        slow["jointSpeeds"][0], weak["jointAccelerations"][0] = "49/100", "99/100"
        a, b, c = check([good, slow, weak])
        self.assertTrue(a.ok, a.error)
        self.assertIn('"a" may be faster', b.error)
        self.assertIn('"a" may accelerate', c.error)
        with self.assertRaises(RobotTooFast):
            certificate(pieces, 2, joint_speeds=[0.49] * 4)

    def test_speed_must_not_jump(self):
        pieces = [[[0, 1], [0], [0], [0]], [[1], [0], [0], [0]]]
        cert = robot_speed_certificate(joints=JOINTS, frames=FRAMES, pieces=pieces, times=[1, 1],
                                       joint_accelerations=[1] * 4)
        self.assertEqual(cert["speedJump"], 1)
        del cert["speedJump"]
        self.assertIn("no acceleration is large enough", check([cert])[0].error)


if __name__ == "__main__":
    unittest.main()
