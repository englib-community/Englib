import math
import random
import unittest
from importlib.util import find_spec

from englib_cert import check, robot_pose_certificate, tool_points

FRAMES = [{"name": "upper", "moves": [("hinge", "z", "a")]},
          {"name": "lower", "on": "upper", "moves": [("shift", [300, 0, 0]), ("slide", "x", "l"),
                                                     ("turn", "x", 0.4), ("hinge", "y", "b")]}]
TIP = {"name": "tip", "frame": "lower", "at": [200, 0, 10]}
ROBOT = {"joints": ["a", "b", "l"], "frames": FRAMES, "points": [TIP]}


def result(**changes):
    fields = {**ROBOT, "errors": [0.001, 0.002, 0.05], "poses": [[0.3, -0.5, 0]],
              "tolerance": 1.2, **changes}
    return check([robot_pose_certificate(**fields)])[0]


@unittest.skipUnless(find_spec("numpy"), "needs numpy")
class RobotPoseTest(unittest.TestCase):
    def test_forward_kinematics(self):
        frames = [{"name": "arm", "moves": [("hinge", "z", "a"), ("shift", [100, 0, 0])]}]
        (at,), = tool_points(joints=["a"], frames=frames, poses=[[math.pi / 2]],
                             points=[{"name": "p", "frame": "arm", "at": [10, 5, 1]}])
        for x, y in zip(at, (-5, 110, 1)):
            self.assertAlmostEqual(x, y, places=6)

    def test_bound_covers_the_errors(self):
        # hinge a: at most 0.001 * 494 mm; hinge b: 0.002 * 200.2 mm; the length: 0.05 mm
        self.assertEqual(result().verdict, "pose-within-tolerance")
        errors, pose = (0.001, 0.002, 0.05), (0.3, -0.5, 0)
        rng = random.Random(1)
        poses = [pose] + [[q + e * rng.choice((-1, 1)) for q, e in zip(pose, errors)]
                          for _ in range(50)]
        at = [p[0] for p in tool_points(poses=poses, **ROBOT)]
        worst = max(math.dist(p, at[0]) for p in at)
        refused = result(tolerance=round(worst * 0.99, 4))
        self.assertIn('"tip" may be', refused.error)
        self.assertIn("Largest shares: a", refused.error)

    def test_wrong_target(self):
        (at,), = tool_points(poses=[[0.3, -0.5, 0]], **ROBOT)
        self.assertTrue(result(targets=[[at]]).ok)
        self.assertFalse(result(targets=[[[at[0] + 1, at[1], at[2]]]]).ok)

    def test_numbers_must_fit(self):
        self.assertIn("give one for each of 3 joints", result(errors=[0, 0]).error)
        self.assertIn("negative", result(errors=[0, 0, -1]).error)
        self.assertIn("value for each of 3 joints",
                      result(poses=[[0, 0]], targets=[[[0, 0, 0]]]).error)


if __name__ == "__main__":
    unittest.main()
