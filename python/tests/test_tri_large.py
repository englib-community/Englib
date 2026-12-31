"""Tests of the finite element producer on larger meshes: the sparse solvers against the full
matrix, and few digits against many (pure Python, no checker needed)."""

import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from englib_cert import tri_error_certificate, tri_fem, tri_goal, tri_grid  # noqa: E402
from englib_cert import tri  # noqa: E402
from englib_cert._common import read_fraction  # noqa: E402


def plate(per_unit):
    """A square with a source, held on its left edge: the arguments of ``tri_fem``."""
    lines = [F(i, per_unit) for i in range(per_unit + 1)]
    nodes, triangles, boundary = tri_grid(lines, lines)
    fixed = [(k, i) for k, i in boundary
             if nodes[triangles[k][i]][0] == nodes[triangles[k][(i + 1) % 3]][0] == 0]
    rest = [s for s in boundary if s not in set(fixed)]
    return dict(nodes=nodes, triangles=triangles, a=1, f=1, fixed=fixed), rest


class Sparse(unittest.TestCase):
    def setUp(self):
        n = 40                                  # a chain of springs, stiff at one end
        self.rows = [{r: 2.0 + (r == 0) * 100} for r in range(n)]
        for r in range(n - 1):
            self.rows[r][r + 1] = self.rows[r + 1][r] = -1.0
        self.b = [1.0 + r % 3 for r in range(n)]
        self.exact = tri._solve_rows(self.rows, self.b)

    def test_full_matrix_solves_it(self):
        for row, b in zip(self.rows, self.b):
            self.assertAlmostEqual(sum(v * self.exact[s] for s, v in row.items()), b, places=9)

    def test_conjugate_gradients(self):
        for x, y in zip(tri._conjugate_gradients(self.rows, self.b), self.exact):
            self.assertAlmostEqual(x, y, places=9)

    def test_no_load(self):
        self.assertEqual(tri._conjugate_gradients(self.rows, [0.0] * 40), [0.0] * 40)

    def test_large_system_uses_the_same_answer(self):
        mesh, _ = plate(12)
        small = tri_fem(**mesh)
        limit, tri._FULL_MATRIX = tri._FULL_MATRIX, 10
        try:
            large = tri_fem(**mesh)
        finally:
            tri._FULL_MATRIX = limit
        for x, y in zip(small, large):
            self.assertAlmostEqual(x, y, places=9)


class Digits(unittest.TestCase):
    def test_six_digits_give_the_same_range(self):
        mesh, rest = plate(6)
        ends = []
        for d in (6, 12):
            cert = tri_error_certificate(U=tri_fem(**mesh), insulated=rest, digits=d, **mesh)
            goal = tri_goal(cert, weight=1, flux_digits=d)["goal"]
            ends.append([float(read_fraction(goal[k])) for k in ("lo", "hi")])
        # the average of x - x²/2 over the square is 1/3
        self.assertTrue(ends[0][0] <= 1 / 3 <= ends[0][1])
        self.assertAlmostEqual(ends[0][0], ends[1][0], places=5)
        self.assertAlmostEqual(ends[0][1], ends[1][1], places=5)


if __name__ == "__main__":
    unittest.main()
