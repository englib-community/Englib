"""Tests of the finite elements with a saturating material."""

import math
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from englib_cert import (check, linear_material, magnetic_curve, read_fraction,  # noqa: E402
                         tri_boundary, tri_error_certificate, tri_grid, tri_law_certificate,
                         tri_law_fem)
from englib_cert.tri_law import _Law  # noqa: E402

CURVE = magnetic_curve([(F(1, 2), 1), (1, 3), (F(3, 2), 20), (2, 100)])


def square(n, **more):
    xs = [F(i, n) for i in range(n + 1)]
    nodes, triangles, edge = tri_grid(xs, xs)
    return dict(dict(nodes=nodes, triangles=triangles, fixed=edge, materials=[CURVE],
                     material=[0] * len(triangles), f=0), **more)


class Curve(unittest.TestCase):
    def test_points(self):
        law = _Law(CURVE)
        for b, h in ((.5, 1), (1, 3), (1.5, 20), (2, 100)):
            self.assertAlmostEqual(law.at(b * b)[0] * b, h, places=8)
        values = [law.at((i / 100) ** 2)[0] * i / 100 for i in range(1, 400)]
        self.assertEqual(values, sorted(values))
        # Close to the straight line between two points.
        for b in (1.1, 1.25, 1.4):
            self.assertAlmostEqual(law.at(b * b)[0] * b, 3 + 34 * (b - 1), delta=.012 * 17)

    def test_growth(self):
        """The growth the checker finds holds from the given slope to every other one."""
        law = _Law(CURVE)
        for i in range(0, 30):
            q = i / 10
            m = law.best(q * q)
            for j in range(0, 80):
                for turn in (0, 1, 2, 3):
                    p = (j / 20 * math.cos(turn), j / 20 * math.sin(turn))
                    vp, vq = law.at(p[0] ** 2 + p[1] ** 2)[0], law.at(q * q)[0]
                    d = (p[0] - q, p[1])
                    got = (vp * p[0] - vq * q) * d[0] + vp * p[1] * d[1]
                    self.assertGreaterEqual(got, m * (d[0] ** 2 + d[1] ** 2) - 1e-9)

    def test_refused(self):
        for points in ([(0, 1)], [(1, 2), (1, 3)], [(1, 2), (2, 2)], []):
            with self.assertRaises(ValueError):
                magnetic_curve(points)
        with self.assertRaises(ValueError):
            _Law({"start": 1, "knots": [(1, F(1, 5))]})


class Certificates(unittest.TestCase):
    def proved(self, cert):
        r = check([cert])[0]
        self.assertTrue(r.ok, r.error)

    def refused(self, cert, words):
        r = check([cert])[0]
        self.assertFalse(r.ok)
        self.assertIn(words, r.error)

    def test_uniform_field(self):
        """A field of 2 T everywhere: no error, and the energy is that of the curve."""
        p = square(3, g=[[0], [2]])
        cert = tri_law_certificate(U=tri_law_fem(**p), **p)
        self.proved(cert)
        law, x = _Law(CURVE), 2000
        by_hand = sum(law.at((2 * (i + .5) / x) ** 2)[0] * 2 * (i + .5) / x * 2 / x
                      for i in range(x))                          # the integral of H over B
        lo, hi = (float(read_fraction(cert["energy"][e])) for e in ("lo", "hi"))
        self.assertAlmostEqual(lo, by_hand, delta=1e-3)
        self.assertAlmostEqual(hi, by_hand, delta=1e-3)

    def test_linear_material(self):
        """Without saturation: the bound of ``tri-error``, and ranges that close in."""
        p = square(4, materials=[linear_material(2)], f=8)
        U = tri_law_fem(**p)
        cert = tri_law_certificate(U=U, **p)
        self.proved(cert)
        old = tri_error_certificate(nodes=p["nodes"], triangles=p["triangles"], a=2, f=[[8]], U=U,
                                    fixed=tri_boundary(p["triangles"]))
        self.assertAlmostEqual(float(read_fraction(cert["tol"])), float(read_fraction(old["tol"])),
                               delta=.2 * float(read_fraction(old["tol"])))

    def test_saturated(self):
        """The ranges of two meshes hold the same true value, and the finer one is narrower."""
        ends = []
        for n in (4, 8):
            p = square(n, f=60)
            cert = tri_law_certificate(U=tri_law_fem(**p), **p)
            self.proved(cert)
            ends.append([float(read_fraction(cert["energy"][e])) for e in ("lo", "hi")])
        (a, b), (c, d) = ends
        self.assertLess(max(a, c), min(b, d))
        self.assertLess(d - c, (b - a) / 2)
        self.refused(dict(cert, f=61), "balance")
        self.refused(dict(cert, tol=str(read_fraction(cert["tol"]) * F(99, 100))), "exceed tol")
        self.refused(dict(cert, energy=dict(cert["energy"], hi=str(F(c)))), "too narrow")
        falls = dict(cert, materials=[{"start": 1, "knots": [[1, "1/5"]]}])
        self.refused(falls, "falls for a growing slope")

    def test_magnet(self):
        """A magnet in a closed box: the load on the slope is in the balance."""
        loads = [(3, 0) if k < 8 else (0, 0) for k in range(32)]
        p = square(4, loads=loads)
        cert = tri_law_certificate(U=tri_law_fem(**p), **p)
        self.proved(cert)
        self.assertLess(float(read_fraction(cert["energy"]["hi"])), 0)


if __name__ == "__main__":
    unittest.main()
