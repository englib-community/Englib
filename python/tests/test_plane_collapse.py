import math
import unittest
from fractions import Fraction

from englib_cert import check, plane_collapse

try:
    import numpy  # noqa: F401
    import scipy  # noqa: F401
    HAVE = True
except ImportError:
    HAVE = False


def square(n):
    """A unit square of ``2 n²`` triangles, pressed from above, on rollers below and at its left."""
    nodes = [(Fraction(i, n), Fraction(j, n)) for j in range(n + 1) for i in range(n + 1)]
    at = lambda i, j: j * (n + 1) + i  # noqa: E731
    triangles = []
    for j in range(n):
        for i in range(n):
            triangles += [[at(i, j), at(i + 1, j), at(i + 1, j + 1)],
                          [at(i, j), at(i + 1, j + 1), at(i, j + 1)]]
    rollers = [(at(i, 0), at(i + 1, 0)) for i in range(n)]
    rollers += [(at(0, j), at(0, j + 1)) for j in range(n)]
    loads = [((at(i, n), at(i + 1, n)), (0, Fraction(-1, n)), None) for i in range(n)]
    return dict(nodes=nodes, triangles=triangles, rollers=rollers, loads=loads)


@unittest.skipUnless(HAVE, "needs numpy and scipy")
class PlaneCollapse(unittest.TestCase):
    def bounds(self, **case):
        cert = plane_collapse(**case)
        return cert, (float(Fraction(cert["lower"]["factor"])),
                      float(Fraction(cert["upper"]["factor"])))

    def test_square_in_compression(self):
        """It collapses at a pressure of exactly 2 c."""
        cert, (lo, hi) = self.bounds(strength=3, **square(2))
        self.assertLessEqual(lo, 6)
        self.assertGreaterEqual(hi, 6)
        self.assertGreater(lo, 5.9)
        self.assertLess(hi, 6.1)
        self.assertTrue(check([cert])[0].ok)

    def test_weight_helps_or_hurts(self):
        """A weight of its own adds to the pressure on the base, so less can be put on top."""
        cert, (lo, hi) = self.bounds(strength=3, weight=(0, -2), **square(2))
        self.assertLess(hi, 5.5)
        self.assertGreater(lo, 3.5)
        self.assertLessEqual(lo, hi)
        self.assertTrue(check([cert])[0].ok)

    def test_square_of_sand(self):
        """With friction it collapses at 2 c cos(phi) / (1 - sin(phi)) = 5."""
        cert, (lo, hi) = self.bounds(strength=1, friction="0.6", **square(2))
        self.assertTrue(4.9 < lo <= 5 <= hi < 5.1, (lo, hi))
        self.assertTrue(check([cert])[0].ok)

    def test_friction_in_some_triangles_has_no_upper_bound(self):
        with self.assertRaisesRegex(ValueError, "every triangle or in none"):
            plane_collapse(strength=1, friction=[0, "0.5"], lower=False, **square(1))

    def test_wrong_claims_are_refused(self):
        cert = plane_collapse(strength=1, **square(1))
        high = dict(cert, upper=dict(cert["upper"], factor="19/10"))
        self.assertFalse(check([high])[0].ok)
        low = dict(cert, lower=dict(cert["lower"], factor="21/10"))
        self.assertFalse(check([low])[0].ok)

    def test_a_ring_has_no_lower_bound(self):
        nodes = [(0, 0), (3, 0), (3, 3), (0, 3), (1, 1), (2, 1), (2, 2), (1, 2)]
        triangles = [[0, 1, 5], [0, 5, 4], [1, 2, 6], [1, 6, 5], [2, 3, 7], [2, 7, 6],
                     [3, 0, 4], [3, 4, 7]]
        with self.assertRaisesRegex(ValueError, "without holes"):
            plane_collapse(nodes, triangles, 1, fixed=[(0, 1)],
                           loads=[((2, 3), (0, -3), None)])

    def test_strength_of_a_footing(self):
        import importlib.util
        from pathlib import Path
        path = Path(__file__).parents[2] / "examples" / "python" / "footing_collapse.py"
        spec = importlib.util.spec_from_file_location("footing_collapse", path)
        example = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(example)
        mesh = example.mesh(8, 3)
        example.mesh = lambda *a, **k: mesh
        cert = example.certificate()
        exact = (2 + math.pi) * 50
        lo, hi = (float(Fraction(cert[b]["factor"])) for b in ("lower", "upper"))
        self.assertTrue(0.95 * exact < lo < exact < hi < 1.15 * exact, (lo, hi))


if __name__ == "__main__":
    unittest.main()
