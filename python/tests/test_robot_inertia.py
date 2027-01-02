import random
import unittest
from fractions import Fraction

from englib_cert import check, links_from_urdf, robot_inertia_certificate


def of_points(masses, box=None):
    """The link made of some masses at points, in exact numbers."""
    m = sum(w for w, _ in masses)
    c = [sum(w * p[i] for w, p in masses) / m for i in range(3)]
    s = [[sum(w * (p[i] - c[i]) * (p[j] - c[j]) for w, p in masses) for j in range(3)]
         for i in range(3)]
    link = {"name": "link", "mass": m, "centre": c,
            "inertia": {"xx": s[1][1] + s[2][2], "yy": s[0][0] + s[2][2], "zz": s[0][0] + s[1][1],
                        "xy": -s[0][1], "xz": -s[0][2], "yz": -s[1][2]}}
    return {**link, "box": box} if box else link


def results(links):
    return check([robot_inertia_certificate([link]) for link in links])


class RobotInertiaTest(unittest.TestCase):
    def test_every_set_of_masses_is_accepted(self):
        rng = random.Random(3)
        box = {"low": [-1, -1, -1], "high": [1, 1, 1]}
        links = []
        for n in (1, 1, 2, 2, 3, 3, 4, 6, 10, 20):      # one or two masses: on the edge
            links.append(of_points([(Fraction(rng.randint(1, 9), 7),
                                     [Fraction(rng.randint(-50, 50), 50) for _ in range(3)])
                                    for _ in range(n)], box))
        links.append(of_points([(Fraction(1), [Fraction(x), Fraction(0), Fraction(0)])
                                for x in (-1, 1)], box))      # all the mass at both ends
        for r in results(links):
            self.assertEqual(r.verdict, "inertia-possible", r.error)

    def test_impossible(self):
        good = of_points([(Fraction(1), [Fraction(x), Fraction(y), Fraction(z)])
                          for x, y, z in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, -1, -1))])
        cases = [({"xx": 100}, "xx is more than"), ({"yy": 100}, "yy is more than"),
                 ({"zz": 100}, "zz is more than"), ({"xy": 50}, "too large")]
        links = [{**good, "inertia": {**good["inertia"], **change}} for change, _ in cases]
        for r, (_, text) in zip(results(links), cases):
            self.assertIn(text, r.error)
        self.assertIn("must be positive", results([{**good, "mass": 0}])[0].error)

    def test_box(self):
        ends = [(Fraction(1), [Fraction(x), Fraction(0), Fraction(0)]) for x in (-1, 1)]
        small, beside = ({"low": [low, -1, -1], "high": [high, 1, 1]}
                         for low, high in (("-9/10", "9/10"), ("1/2", 3)))
        a, b = results([of_points(ends, small), of_points(ends, beside)])
        self.assertIn("reach outside it along x", a.error)
        self.assertIn("centre of mass is outside the box along x", b.error)

    def test_turned_axes_of_urdf(self):
        # a rod along the y axis of the link, described in axes turned about x by a quarter turn
        rod = """<robot name="r"><link name="rod"><inertial>
          <origin xyz="0 0.5 0" rpy="-1.5707963267948966 0 0"/><mass value="1"/>
          <inertia ixx="0.0834" iyy="0.0834" izz="0.0002" ixy="0" ixz="0" iyz="0"/></inertial>
          <collision><origin xyz="0 0.5 0"/><geometry><box size="0.04 1 0.04"/></geometry>
          </collision></link></robot>"""
        link, = links_from_urdf(rod)
        self.assertAlmostEqual(link["centre"][2], 0.5)
        self.assertAlmostEqual(link["box"]["high"][2], 1)
        self.assertTrue(results([link])[0].ok)
        wrong, = links_from_urdf(rod.replace('rpy="-1.5707963267948966 0 0"', ""))
        self.assertIn("reach outside it along z", results([wrong])[0].error)


if __name__ == "__main__":
    unittest.main()
