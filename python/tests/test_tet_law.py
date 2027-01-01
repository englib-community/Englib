"""Tests of the finite elements with a conductivity that depends on the temperature."""

import json
import math
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from englib_cert import (check, read_fraction, tet_error_certificate, tet_film,  # noqa: E402
                         tet_grid, tet_law_certificate, tet_law_fem, tet_law_goal, tet_spread)

STEEL = [(20, 54), (200, 47), (400, 40), (600, 34)]


def bar(n, materials=(STEEL,), hot=620, film=None, **more):
    """A bar of length 1 along x, held at 20 at x = 0 and at ``hot`` (or cooled) at x = 1."""
    xs, ys = [F(i, n) for i in range(n + 1)], [F(i, n) for i in range(n // 2 + 1)]
    nodes, tets, surface = tet_grid(xs, ys, ys)

    def end(v):
        return [x for x in surface if all(nodes[nd][0] == v for j, nd in enumerate(tets[x[0]])
                                          if j != x[1])]
    problem = dict(nodes=nodes, tetrahedra=tets, materials=list(materials),
                   material=[0] * len(tets), f=0, fixed=[{"faces": end(0), "value": 20}])
    if film:
        problem["exchange"] = tet_film(nodes, tets, end(1), *film)
    else:
        problem["fixed"].append({"faces": end(1), "value": hot})
    return dict(problem, **more), end


def conducted(u):
    """The integral of the conductivity of steel from 20 to ``u``, and that of ``t k(t)``."""
    flat = first = 0.0
    for (a, x), (b, y) in zip(STEEL, STEEL[1:]):
        if u > a:
            top = min(u, b)
            s = (y - x) / (b - a)
            flat += (x - s * a) * (top - a) + s * (top ** 2 - a ** 2) / 2
            first += (x - s * a) * (top ** 2 - a ** 2) / 2 + s * (top ** 3 - a ** 3) / 3
    if u > STEEL[-1][0]:
        flat += STEEL[-1][1] * (u - STEEL[-1][0])
        first += STEEL[-1][1] * (u ** 2 - STEEL[-1][0] ** 2) / 2
    return flat, first


def middle(problem):
    """Weights for the average over the whole bar."""
    return [4] * len(problem["tetrahedra"])


class Certificates(unittest.TestCase):
    def proved(self, cert):
        verdict = check([cert])[0]
        self.assertTrue(verdict.ok, verdict.error)
        return [float(read_fraction(cert["goal"][e])) for e in ("lo", "hi")]

    def refused(self, cert, word):
        verdict = check([cert])[0]
        self.assertFalse(verdict.ok)
        self.assertIn(word, verdict.error)

    def test_known_average(self):
        """A bar with two fixed ends: the heat flux is constant, so the average temperature is the
        integral of u k(u) over the integral of k(u)."""
        flat, first = conducted(620)
        true = first / flat
        widths = []
        for n in (4, 8):
            problem, _ = bar(n)
            cert = tet_law_certificate(U=tet_law_fem(**problem), **problem)
            lo, hi = self.proved(tet_law_goal(cert, weight=middle(problem)))
            self.assertLess(lo, true)
            self.assertLess(true, hi)
            widths.append(hi - lo)
        self.assertLess(widths[1], widths[0] / 2.5)
        # The constant conductivity at 20 degrees gives 320: outside.
        self.assertLess(hi, 320)

    def test_cooled_end(self):
        """One end cooled by air, heat made inside, and the average over the cooled end."""
        problem, end = bar(4, film=(30, 20), f=5000)
        cert = tet_law_certificate(U=tet_law_fem(**problem), **problem)
        face = tet_spread(problem["nodes"], problem["tetrahedra"], end(1), 1)
        lo, hi = self.proved(tet_law_goal(cert, face_weight=face))
        # Per area, with the flux q that leaves at the end: q = 30 (u - 20), and what is conducted
        # from there to the cold end is 5000/2 - q.
        a, b = 20.0, 200.0
        for _ in range(80):
            u = (a + b) / 2
            a, b = (u, b) if conducted(u)[0] < 2500 - 30 * (u - 20) else (a, u)
        self.assertLess(lo, a)
        self.assertLess(a, hi)
        self.assertLess(hi - lo, 20)

    def test_only_air(self):
        problem, end = bar(4, film=(30, 20), f=5000)
        problem["fixed"] = []
        cert = tet_law_certificate(U=tet_law_fem(**problem), **problem)
        lo, hi = self.proved(tet_law_goal(cert, weight=middle(problem)))
        self.assertLess(lo, hi)

    def test_constant_material(self):
        """With a constant conductivity the bound is about that of the linear kind."""
        problem, _ = bar(4, materials=[[(20, 50)]], f=1000)
        U = tet_law_fem(**problem)
        cert = tet_law_certificate(U=U, **problem)
        self.assertTrue(check([cert])[0].ok)
        del problem["materials"], problem["material"]
        linear = tet_error_certificate(U=U, a=50, **problem)
        kept = float(read_fraction(cert["kept"]))
        self.assertAlmostEqual(float(read_fraction(cert["tol"])),
                               float(read_fraction(linear["tol"])) / math.sqrt(kept), places=3)

    def test_wrong_certificates(self):
        problem, _ = bar(4)
        cert = tet_law_goal(tet_law_certificate(U=tet_law_fem(**problem), **problem),
                            weight=middle(problem))

        def edit(change):
            c = json.loads(json.dumps(cert))
            change(c)
            return c
        self.proved(cert)
        for change, word in (
                (lambda c: c.update(materials=[[[20, 54]]]), "tol"),
                (lambda c: c.update(materials=[[[20, 54], [20, 50]]]), "grow"),
                (lambda c: c.update(materials=[[[20, 54], [200, -1]]]), "above 0"),
                (lambda c: c.update(material=[1] * len(c["material"])), "no material"),
                (lambda c: c.update(kept="99/100"), "second field"),
                (lambda c: c.update(kept=1), "kept"),
                (lambda c: c.update(second=[[0] * 4 for _ in c["second"]]), "second field"),
                (lambda c: c["second"][5].__setitem__(0, 7), "second field"),
                (lambda c: c["flow"][5].__setitem__(0, 7), "tetrahedron"),
                (lambda c: c.update(tol=1), "tol"),
                (lambda c: c["goal"].update(hi=c["goal"]["lo"]), "range"),
                (lambda c: c["goal"].update(tol="1/100"), "goal.tol"),
                (lambda c: c["goal"].update(share=[0, 0]), "share"),
                (lambda c: c["goal"]["turn"].__setitem__(3, 10 ** 6), "goal"),
                (lambda c: c["goal"]["z"].__setitem__(0, 1), "goal")):
            with self.subTest(word=word):
                self.refused(edit(change), word)


class Producer(unittest.TestCase):
    def test_errors(self):
        problem, end = bar(4)
        U = tet_law_fem(**problem)
        for more, word in ((dict(materials=[[]]), "at least one point"),
                           (dict(materials=[[(20, 1), (20, 2)]]), "grow"),
                           (dict(materials=[[(20, 0)]]), "above 0"),
                           (dict(material=[0]), "one material per tetrahedron"),
                           (dict(material=[3] * len(problem["tetrahedra"])), "no such material"),
                           (dict(materials=[[(20, 50), (600, 1)]]), "no proof found")):
            with self.subTest(word=word), self.assertRaisesRegex(ValueError, word):
                tet_law_certificate(U=U, **dict(problem, **more))
        cert = tet_law_certificate(U=U, **problem)
        with self.assertRaisesRegex(ValueError, "fixed faces"):
            tet_law_goal(cert, face_weight={end(0)[0]: 1})
        with self.assertRaisesRegex(ValueError, "one weight"):
            tet_law_goal(cert, weight=[1])


if __name__ == "__main__":
    unittest.main()
