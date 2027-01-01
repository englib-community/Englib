"""``elastic-tet-error``: 3D elasticity on tetrahedra, against problems with a known solution."""

import copy
import random
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

try:
    import numpy  # noqa: F401
    import scipy  # noqa: F401
    HAVE = True
except ImportError:
    HAVE = False

from englib_cert import (ENGLIB_HOME, check, elastic_isotropic,  # noqa: E402
                         elastic_tet_error_certificate, elastic_tet_fem, elastic_tet_goal,
                         elastic_tet_spread, read_fraction, tet_boundary, tet_grid)
from englib_cert.elastic_tet import _V, _element_stress, _minus, _pieces, _push  # noqa: E402
from englib_cert.tet import _FACE, _cross, _normals, _six_volumes  # noqa: E402

CHECKER = ENGLIB_HOME / ".lake" / "build" / "bin" / "englib-check"
E, NU = 100, F(3, 10)
STEEL = elastic_isotropic(E, NU)


def block(n=1, length=2, shake=0):
    """A bar of section 1 × 1 along ``x``: its mesh and the faces at ``x = 0``, ``x = length``,
    ``y = 0`` and ``z = 0``. ``shake`` moves the inner nodes, so that no edge is along an axis."""
    xs = [F(i, n) for i in range(length * n + 1)]
    ys = [F(i, n) for i in range(n + 1)]
    nodes, tets, surface = tet_grid(xs, ys, ys)
    rng = random.Random(5)
    for v, p in enumerate(nodes):
        if shake and 0 < p[0] < length and 0 < p[1] < 1 and 0 < p[2] < 1:
            nodes[v] = tuple(c + F(rng.randint(-9, 9) * shake, 100 * n) for c in p)

    def at(a, v):
        return [(k, i) for k, i in surface if all(nodes[tets[k][j]][a] == v for j in _FACE[i])]
    return dict(nodes=nodes, tetrahedra=tets), at(0, 0), at(0, length), at(1, 0), at(2, 0)


def ends(cert):
    return [read_fraction(cert["goal"][e]) for e in ("lo", "hi")]


class Element(unittest.TestCase):
    Q = [(F(0), F(0), F(0)), (F(2), F(1), F(0)), (F(0), F(3), F(1)), (F(1), F(0), F(2))]

    def test_linear_stress(self):
        """The element gives back a linear stress from its tractions, exactly."""
        const, d = [F(v) for v in (3, -1, 2, 5, -4, 7)], [F(1), F(-2), F(3)]

        def stress(p):
            return [const[v] + (d[v] * p[v] if v < 3 else 0) for v in range(6)]
        N = _normals(self.Q)
        w = [[sum(stress(self.Q[j])[_V[a][q]] * N[i][q] for q in range(3)) for a in range(3)]
             for i in range(4) for j in _FACE[i]]
        got = _element_stress(self.Q, _six_volumes(self.Q), w, d)
        self.assertEqual(got, [[stress(p) for p in P] for P in _pieces(self.Q)])

    def test_push(self):
        """Three forces on a face with a given sum and moment."""
        rng = random.Random(1)
        for _ in range(50):
            y = [tuple(F(rng.randint(-9, 9)) for _ in range(3)) for _ in range(3)]
            if not any(_cross(_minus(y[1], y[0]), _minus(y[2], y[0]))):
                continue
            f, m = ([F(rng.randint(-9, 9)) for _ in range(3)] for _ in range(2))
            g = _push(f, m, y)
            self.assertEqual([sum(v[a] for v in g) for a in range(3)], f)
            arms = [_cross(_minus(y[c], y[0]), g[c]) for c in range(3)]
            self.assertEqual([sum(v[a] for v in arms) for a in range(3)], m)


@unittest.skipUnless(HAVE and CHECKER.exists(), "needs numpy, scipy and lake build englib-check")
class Checked(unittest.TestCase):
    def accept(self, cert):
        verdict = check([cert])[0]
        self.assertTrue(verdict.ok, verdict.error)

    def refuse(self, cert, word):
        verdict = check([cert])[0]
        self.assertFalse(verdict.ok)
        self.assertIn(word, verdict.error)

    def pulled(self, shake=0, **more):
        """A bar pulled by a force of 1, free to get thinner: the solution is linear."""
        mesh, left, right, back, low = block(shake=shake, n=2 if shake else 1)
        problem = dict(mesh, C=STEEL, fixed=[{"faces": left, "parts": "x"},
                                             {"faces": back, "parts": "y"},
                                             {"faces": low, "parts": "z"}],
                       forces=elastic_tet_spread(faces=right, total=(1, 0, 0), **mesh), **more)
        cert = elastic_tet_error_certificate(U=elastic_tet_fem(**problem), **problem)
        return elastic_tet_goal(cert, face_weight=elastic_tet_spread(
            faces=right, total=(1, 0, 0), **mesh)), mesh, right

    def test_pulled_bar(self):
        """Linear elements are exact here: the bound is almost 0, the end moves by F L / E A."""
        for shake in (0, 1):
            cert, _, _ = self.pulled(shake)
            self.accept(cert)
            self.assertLess(read_fraction(cert["tol"]), F(1, 10 ** 4))
            lo, hi = ends(cert)
            self.assertLessEqual(lo, F(2, E))
            self.assertLessEqual(F(2, E), hi)
            self.assertLess(hi - lo, F(1, 10 ** 6))

    def test_wrong(self):
        cert, _, _ = self.pulled()
        bad = copy.deepcopy(cert)
        bad["forces"][0]["value"][0] = "3/4"
        self.refuse(bad, "force")
        bad = copy.deepcopy(cert)
        bad["u"][0][0] = "1/100"
        self.refuse(bad, "fixed part")
        bad = copy.deepcopy(cert)
        bad["stress"][0][0][3] = 1
        self.refuse(bad, "tetrahedron 0")
        bad = dict(cert, free=cert["free"][1:])
        self.refuse(bad, "listed neither")
        bad = dict(cert, goal=dict(cert["goal"], hi=cert["goal"]["lo"]))
        self.refuse(bad, "too narrow")
        bad = copy.deepcopy(cert)
        bad["materials"][0][0][0] = -1
        self.refuse(bad, "positive definite")
        # a free face that is also fixed would be read in only one of the two ways
        bad = dict(cert, free=cert["free"] + cert["fixed"][0]["faces"][:1])
        self.refuse(bad, "fixed and in free")

    def test_weight(self):
        """A bar that hangs by its end, held so that it stays prismatic: its energy is known.
        ``u_x = g (2 x - x² / 2) / M`` with ``M = C₁₁``, so the energy is ``g² · 8 / (3 M)``."""
        mesh, left, right, _, _ = block(n=2)
        nodes, tets = mesh["nodes"], mesh["tetrahedra"]
        side = {a: [(k, i) for k, i in tet_boundary(tets)
                    if {nodes[tets[k][j]][a] for j in _FACE[i]} in ({0}, {1})]
                for a in (1, 2)}
        problem = dict(mesh, C=STEEL, b=(3, 0, 0),
                       fixed=[{"faces": left, "parts": "x"}, {"faces": side[1], "parts": "y"},
                              {"faces": side[2], "parts": "z"}])
        U = elastic_tet_fem(**problem)
        cert = elastic_tet_error_certificate(U=U, **problem)
        cert = elastic_tet_goal(cert, face_weight=elastic_tet_spread(
            faces=right, total=(1, 0, 0), **mesh))
        self.accept(cert)
        lo, hi = ends(cert)
        true = F(3 * 2) / STEEL[0][0]                # g L² / (2 M)
        self.assertLessEqual(lo, true)
        self.assertLessEqual(true, hi)
        self.assertLess(hi - lo, true / 2)
        # Galerkin: the energy of the error is the true energy less that of u_h (twice the work).
        work = sum(3 * _six_volumes([nodes[v] for v in t]) / 6 * sum(F(U[v][0]) for v in t) / 4
                   for t in tets)
        error2 = float(F(9 * 8) / (3 * STEEL[0][0]) - work)
        tol = float(read_fraction(cert["tol"]))
        self.assertGreater(tol ** 2, error2 * (1 - 1e-6))
        self.assertLess(tol ** 2, 9 * error2)

    def test_heated(self):
        """A heated part held at both ends: the stress along it is ``-E α T``, and it is free to
        swell sideways."""
        mesh, left, right, back, low = block()
        heat = F(1, 100)                             # α T
        load = [sum(r[:3]) * heat for r in STEEL]
        n = len(mesh["tetrahedra"])
        problem = dict(mesh, C=STEEL, prestress=[load] * n,
                       fixed=[{"faces": left + right, "parts": "x"}, {"faces": back, "parts": "y"},
                              {"faces": low, "parts": "z"}])
        cert = elastic_tet_error_certificate(U=elastic_tet_fem(**problem), **problem)
        cert = elastic_tet_goal(cert, stress_weight=[(F(1, 2), 0, 0, 0, 0, 0)] * n)
        self.accept(cert)
        lo, hi = ends(cert)
        self.assertLessEqual(lo, -E * heat)
        self.assertLessEqual(-E * heat, hi)
        self.assertLess(hi - lo, F(1, 1000))

    def test_two_materials(self):
        """Two bars in a row with different stiffness, Poisson's ratio 0: both are stretched."""
        mesh, left, right, back, low = block()
        nodes, tets = mesh["nodes"], mesh["tetrahedra"]
        half = [int(all(nodes[v][0] >= 1 for v in t)) for t in tets]
        problem = dict(mesh, materials=[elastic_isotropic(100, 0), elastic_isotropic(50, 0)],
                       material=half, fixed=[{"faces": left, "parts": "xyz"}],
                       forces=elastic_tet_spread(faces=right, total=(1, 0, 0), **mesh))
        cert = elastic_tet_error_certificate(U=elastic_tet_fem(**problem), **problem)
        cert = elastic_tet_goal(cert, face_weight=elastic_tet_spread(
            faces=right, total=(1, 0, 0), **mesh))
        self.accept(cert)
        lo, hi = ends(cert)
        self.assertLessEqual(lo, F(3, 100))
        self.assertLessEqual(F(3, 100), hi)
        self.assertLess(hi - lo, F(1, 10 ** 6))

    def test_loose(self):
        """A part that can still move as a rigid body is refused by the producer."""
        mesh, left, right, _, _ = block()
        problem = dict(mesh, C=STEEL, fixed=[{"faces": left, "parts": "x"}],
                       forces=elastic_tet_spread(faces=right, total=(1, 0, 1), **mesh))
        with self.assertRaisesRegex(ValueError, "rigid body"):
            elastic_tet_error_certificate(U=[(0, 0, 0)] * len(mesh["nodes"]), **problem)


if __name__ == "__main__":
    unittest.main()
