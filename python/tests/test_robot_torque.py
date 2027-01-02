import copy
import math
import unittest
from importlib.util import find_spec

from englib_cert import (RobotTooWeak, check, joint_torques, masses_from_urdf,
                         robot_torque_certificate)

G = 9.80665
URDF = """<robot name="r"><link name="base"/>
 <link name="arm"><inertial><origin xyz="0.1 0.02 0.3" rpy="0.3 -0.2 0.5"/><mass value="4"/>
  <inertia ixx="0.05" iyy="0.06" izz="0.03" ixy="0.004" ixz="-0.003" iyz="0.002"/></inertial>
  <visual><geometry><mesh filename="arm.stl"/></geometry></visual></link>
 <link name="slider"><inertial><origin xyz="0 0.05 0.1"/><mass value="2"/>
  <inertia ixx="0.01" iyy="0.012" izz="0.009" ixy="0" ixz="0.001" iyz="0"/></inertial></link>
 <link name="hand"><inertial><origin xyz="0.05 0 0" rpy="0 0.4 0"/><mass value="1.5"/>
  <inertia ixx="0.002" iyy="0.004" izz="0.003" ixy="0" ixz="0" iyz="0"/></inertial></link>
 <joint name="a" type="revolute"><parent link="base"/><child link="arm"/>
  <origin xyz="0 0 0.2" rpy="0.1 0 0"/><axis xyz="0 1 0"/><limit lower="-3" upper="3"/></joint>
 <joint name="b" type="prismatic"><parent link="arm"/><child link="slider"/>
  <origin xyz="0 0 0.4" rpy="0 0.2 0"/><axis xyz="0 0 1"/><limit lower="0" upper="1"/></joint>
 <joint name="c" type="revolute"><parent link="slider"/><child link="hand"/>
  <origin xyz="0.1 0 0.1"/><axis xyz="0.6 0 0.8"/><limit lower="-3" upper="3"/></joint></robot>"""
PIECE = [[0.2, 0.7, -0.9, 0.4], [0.1, 0, 0.6, -0.4], [-0.3, 1.5, 0, -0.8]]


def reference(urdf, piece, T, t):
    """The torques from the sum of tr(dM/dq J M''ᵀ) over the links, with 4 by 4 matrices
    read straight from the URDF: no code is shared with Englib."""
    import xml.etree.ElementTree as ET

    import numpy as np
    root = ET.fromstring(urdf)
    numbers = lambda s: np.array([float(v) for v in s.split()])      # noqa: E731

    def about(axis, angle):
        x, y, z = axis
        K = np.array([[0, -z, y], [z, 0, -x], [-y, x, 0]])
        return np.eye(3) + math.sin(angle) * K + (1 - math.cos(angle)) * K @ K

    def rigid(R, p):
        M = np.eye(4)
        M[:3, :3], M[:3, 3] = R, p
        return M

    def origin(node):
        o = node.find("origin")
        r, p, y = numbers(o.get("rpy", "0 0 0"))
        return rigid(about((0, 0, 1), y) @ about((0, 1, 0), p) @ about((1, 0, 0), r),
                     numbers(o.get("xyz", "0 0 0")))

    def place(q):
        M, out = np.eye(4), []
        for joint, value in zip(root.findall("joint"), q):
            axis = numbers(joint.find("axis").get("xyz"))
            move = (rigid(np.eye(3), axis * value) if joint.get("type") == "prismatic"
                    else rigid(about(axis, value), np.zeros(3)))
            M = M @ origin(joint) @ move
            out.append(M)
        return out

    at = lambda s: np.array([sum(c * (s / T) ** i for i, c in enumerate(p))      # noqa: E731
                             for p in piece])
    pseudo = []
    for link in root.findall("link")[1:]:
        body = link.find("inertial")
        m, i = float(body.find("mass").get("value")), body.find("inertia")
        xx, yy, zz, xy, xz, yz = (float(i.get(k)) for k in ("ixx", "iyy", "izz", "ixy", "ixz",
                                                            "iyz"))
        full = np.array([[xx, xy, xz], [xy, yy, yz], [xz, yz, zz]])
        J = rigid(np.trace(full) / 2 * np.eye(3) - full, np.zeros(3))
        J[3, 3] = m
        O = origin(body)
        pseudo.append(O @ J @ O.T)
    h = 1e-3
    second = [(-a + 16 * b - 30 * c + 16 * d - e) / (12 * h * h) for a, b, c, d, e in
              zip(*(place(at(t + k * h)) for k in (-2, -1, 0, 1, 2)))]
    out = []
    for j in range(3):
        step = np.eye(3)[j] * 1e-5
        slopes = [(a - b) / 2e-5 for a, b in zip(place(at(t) + step), place(at(t) - step))]
        out.append(sum(np.trace(D @ J @ A.T) + G * (D @ J)[2, 3]
                       for D, J, A in zip(slopes, pseudo, second)))
    return out


@unittest.skipUnless(find_spec("numpy"), "needs numpy")
class RobotTorqueTest(unittest.TestCase):
    def test_against_another_method(self):
        robot, T = masses_from_urdf(URDF), 1.3
        at = [0.1, 0.5, 0.9, 1.2]
        for row, t in zip(joint_torques(**robot, pieces=[PIECE], times=[T], at=at), at):
            for value, other in zip(row, reference(URDF, PIECE, T, t)):
                self.assertAlmostEqual(value, other, delta=1e-5 * (1 + abs(other)))

    def test_near_the_largest(self):
        robot, T = masses_from_urdf(URDF), 1.3
        rows = joint_torques(**robot, pieces=[PIECE], times=[T],
                             at=[T * i / 400 for i in range(401)])
        most = [max(abs(r[j]) for r in rows) for j in range(3)]
        cert = robot_torque_certificate(**robot, pieces=[PIECE], times=[T],
                                        torques=[1.02 * m for m in most])
        result = check([cert])[0]
        self.assertEqual(result.verdict, "torque-within-limits", result.error)
        for j, name in enumerate("abc"):
            less = [(0.99 if i == j else 1.02) * m for i, m in enumerate(most)]
            with self.assertRaises(RobotTooWeak) as e:
                robot_torque_certificate(**robot, pieces=[PIECE], times=[T], torques=less)
            self.assertEqual(e.exception.joint, name)
            wrong = copy.deepcopy(cert)
            wrong["torques"][j] = f"{int(less[j] * 1000)}/1000"
            self.assertIn(f'joint "{name}"', check([wrong])[0].error)

    def test_impossible_inertia(self):
        cert = robot_torque_certificate(**masses_from_urdf(URDF), pieces=[PIECE], times=[2],
                                        torques=[100, 100, 100])
        cert["links"][0]["inertia"]["xx"] = 1
        self.assertIn("real body", check([cert])[0].error)


if __name__ == "__main__":
    unittest.main()
