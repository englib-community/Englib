import copy
import math
import unittest
from importlib.util import find_spec

from englib_cert import (RobotTooNear, check, joint_path, robot_clearance_certificate,
                         robot_from_urdf, spline_path)

FRAMES = [{"name": "arm", "moves": [("hinge", "z", "shoulder")]}]
ARM = {"name": "arm", "frame": "arm", "points": [[0, 0, 0], [1, 0, 0]], "radius": "1/20"}


def post(x, y, radius="1/20"):
    return {"name": "post", "points": [[x, y, 0]], "radius": radius}


def certificate(body, path=((0,), (1,)), **changes):
    fields = {"joints": ["shoulder"], "frames": FRAMES, "bodies": [ARM, body],
              "pieces": joint_path(path), "clearance": "1/100"}
    fields.update(changes)
    return robot_clearance_certificate(**fields)


def result(cert):
    return check([cert])[0]


@unittest.skipUnless(find_spec("scipy"), "needs numpy and scipy")
class RobotClearanceTest(unittest.TestCase):
    def test_arm_passes_beside_a_post(self):
        # the arm turns from 0 to 1 rad; the post is at -0.2 rad
        cert = certificate(post(math.cos(-0.2), math.sin(-0.2)))
        self.assertEqual(result(cert).verdict, "motion-clear")

    def test_post_between_two_clear_positions(self):
        body = post(0.8 * math.cos(0.5), 0.8 * math.sin(0.5))
        for q in (0, 1):
            self.assertTrue(result(certificate(body, ((q,), (q,)))).ok)
        with self.assertRaises(RobotTooNear) as caught:
            certificate(body)
        self.assertAlmostEqual(caught.exception.time, 0.5, places=2)

    def test_checker_refuses_what_the_search_would(self):
        cert = certificate(post(math.cos(-0.2), math.sin(-0.2)))
        for x, y in ((0.8 * math.cos(0.5), 0.8 * math.sin(0.5)), (1, 0), (0.5, 0.1)):
            wrong = copy.deepcopy(cert)
            wrong["bodies"][1]["points"] = [
                [f"{round(1000 * x)}/1000", f"{round(1000 * y)}/1000", 0]]
            self.assertIn('"arm" and "post"', result(wrong).error)

    def test_cuts_must_fill_the_piece(self):
        cert = certificate(post(-1, 0))
        cert["pieces"][0]["cuts"] = [{"depth": 1}]
        self.assertIn("do not fill", result(cert).error)
        cert["pieces"][0]["cuts"] = [{"depth": 1}] * 3
        self.assertIn("do not fill", result(cert).error)

    def test_limits_hold_between_the_ends(self):
        # q = 4 t (1 - t) reaches 1 in the middle, and is 0 at both ends
        bump = [[[0, 4, -4]]]
        self.assertTrue(result(certificate(post(-1, 0), pieces=bump, limits=[[0, "1.01"]])).ok)
        refused = result(certificate(post(-1, 0), pieces=bump, limits=[[0, "0.9"]], max_depth=6))
        self.assertIn("limits", refused.error)

    def test_pieces_follow_each_other(self):
        cert = certificate(post(-1, 0), pieces=[[[0, 1]], [[2, 0]]])
        self.assertTrue(result(cert).ok)
        del cert["jump"]
        self.assertIn("jumps", result(cert).error)

    def test_spline(self):
        from scipy.interpolate import CubicSpline
        path = spline_path(CubicSpline([0, 1, 3, 4], [[0], [0.7], [0.3], [1]]))
        cert = certificate(post(-1, 0), pieces=path)
        self.assertNotIn("jump", cert)
        self.assertTrue(result(cert).ok)
        for piece, start, end in zip(path, (0, 0.7, 0.3), (0.7, 0.3, 1)):
            self.assertAlmostEqual(float(piece[0][0]), start, places=10)
            self.assertAlmostEqual(float(sum(piece[0])), end, places=10)

    def test_slide_and_turned_axes(self):
        # a carriage slides along x and lowers a rod
        frames = [{"name": "carriage", "moves": [("slide", "x", "x")]},
                  {"name": "rod", "on": "carriage", "moves": [
                      ("shift", [0, 0, 1]), ("turn", "y", math.pi / 2), ("slide", "x", "down")]}]
        rod = {"name": "rod", "frame": "rod", "points": [[0, 0, 0], ["1/2", 0, 0]], "radius": 0}
        box = {"name": "box", "radius": 0, "points": [[x, y, z] for x in (1, 2) for y in (-1, 1)
                                                      for z in (0, "3/10")]}
        make = lambda low: robot_clearance_certificate(      # noqa: E731
            joints=["x", "down"], frames=frames, bodies=[rod, box], clearance="1/100",
            pieces=joint_path([(0, 0), (1.5, 0), (1.5, low)]))
        self.assertTrue(result(make(0.15)).ok)
        with self.assertRaises(RobotTooNear):
            make(0.25)

    def test_urdf(self):
        robot = robot_from_urdf("""<robot name="r"><link name="base"/><link name="arm"><collision>
          <origin xyz="0.5 0 0" rpy="0 1.5707963267948966 0"/><geometry>
          <cylinder length="1" radius="0.05"/></geometry></collision></link>
          <joint name="shoulder" type="revolute"><parent link="base"/><child link="arm"/>
          <axis xyz="0 0 -1"/><limit lower="-1" upper="1"/></joint></robot>""")
        self.assertEqual(robot["joints"], ["shoulder"])
        # about the axis downwards, a positive value turns the arm towards -y
        make = lambda y: robot_clearance_certificate(      # noqa: E731
            **{**robot, "bodies": [*robot["bodies"], post(0.8, y)]},
            pieces=joint_path([(0,), (1,)]), clearance="1/100")
        self.assertTrue(result(make(0.2)).ok)
        with self.assertRaises(RobotTooNear):
            make(-0.4)
        with self.assertRaises(ValueError):
            robot_from_urdf('<robot name="r"><link name="a"><collision><geometry>'
                            '<mesh filename="a.stl"/></geometry></collision></link></robot>')


if __name__ == "__main__":
    unittest.main()
