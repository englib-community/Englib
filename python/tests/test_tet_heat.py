"""``tet-heat-error``: heat over time on tetrahedra, against problems with a known solution."""

import copy
import math
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from englib_cert import (ENGLIB_HOME, check, heat_times, read_fraction,  # noqa: E402
                         tet_average, tet_film, tet_heat_certificate, tet_heat_fem, tet_spread)
from englib_cert.tet import _points, _six_volumes  # noqa: E402
from test_tet import bar  # noqa: E402

CHECKER = ENGLIB_HOME / ".lake" / "build" / "bin" / "englib-check"


def cooled(x, t, terms=200):
    """A wall from 0 to 1 that starts at 1 and has both faces at 0 from time 0 on."""
    return sum(4 / (math.pi * j) * math.sin(math.pi * j * x) * math.exp(-(math.pi * j) ** 2 * t)
               for j in range(1, terms, 2))


def cooled_average(t, terms=2000):
    return sum(8 / (math.pi * j) ** 2 * math.exp(-(math.pi * j) ** 2 * t)
               for j in range(1, terms, 2))


def stored_error(mesh, u, value):
    """The true ``Σ ∫ (u - u_h)²`` at one time, for a solution that depends on ``x`` alone."""
    total = 0.0
    for t in mesh["tetrahedra"]:
        Q = [tuple(float(v) for v in mesh["nodes"][nd]) for nd in t]
        for lam, w in _points():
            x = sum(lm * q[0] for lm, q in zip(lam, Q))
            total += _six_volumes(Q) * w * (value(x) - sum(
                lm * float(u[nd]) for lm, nd in zip(lam, t))) ** 2
    return math.sqrt(total)


@unittest.skipUnless(CHECKER.exists(), "needs lake build englib-check")
class Checked(unittest.TestCase):

    def refused(self, cert, word):
        verdict = check([cert], CHECKER)[0]
        self.assertFalse(verdict.ok)
        self.assertIn(word, verdict.error)

    def test_sudden_cooling(self):
        """The bound holds against the series solution, and shrinks with the steps and the mesh."""
        last = None
        for n, steps in ((4, 8), (8, 32)):
            mesh, left, right = bar(n)
            times = heat_times(F(1, 5), steps, growth=1 + F(4, steps))
            problem = dict(mesh, m=1, a=1, f=0, fixed=[{"faces": left + right, "value": 0}],
                           initial=1, times=times)
            U = tet_heat_fem(**problem)
            vol = F(2, n) ** 2
            average = tet_average(cells=range(len(mesh["tetrahedra"])), **mesh)
            cert = tet_heat_certificate(U=U, goals=[
                {"weight": average, "first": steps, "last": steps},
                {"weight": average, "first": steps // 2, "last": steps}], **problem)
            verdict = check([cert], CHECKER)[0]
            self.assertTrue(verdict.ok, verdict.error)
            tol = float(read_fraction(cert["tol"])) / math.sqrt(vol)
            true = max(stored_error(mesh, U[i], lambda x: cooled(x, float(times[i])))
                       for i in range(1, steps + 1)) / math.sqrt(vol)
            self.assertLessEqual(true, tol)
            self.assertTrue(last is None or tol < 0.8 * last, (last, tol))
            last = tol
            for g in cert["goals"]:
                for i in range(g["first"], steps + 1):
                    want = cooled_average(float(times[i]))
                    self.assertLessEqual(read_fraction(g["lo"]), want)
                    self.assertGreaterEqual(read_fraction(g["hi"]), want)

    def small(self, theta=1, **more):
        mesh, left, right = bar(2)
        problem = dict(mesh, m=2, a=3, c=F(1, 2), f=1, fixed=[{"faces": left, "value": 10}],
                       inflow=tet_spread(faces=right[:3], total=2, **mesh),
                       exchange=tet_film(faces=right[3:], film=4, outside=5, **mesh),
                       initial=10, times=[0, F(1, 10), F(1, 4)], factor=[0, 1, F(1, 2)])
        problem.update(more)
        weight = tet_average(cells=[0, 1, 2], **mesh)
        return tet_heat_certificate(U=tet_heat_fem(theta=theta, **problem), goals=[
            {"weight": weight, "first": 0, "last": 2}], **problem)

    def test_everything_at_once(self):
        for theta in (1, F(1, 2)):
            verdict = check([self.small(theta)], CHECKER)[0]
            self.assertTrue(verdict.ok, verdict.error)
        mesh, _, _ = bar(2)
        many = len(mesh["tetrahedra"])
        cert = self.small(m_cells=[1 + k % 2 for k in range(many)],
                          a_cells=[2 + k % 3 for k in range(many)],
                          f_cells=[k % 2 for k in range(many)],
                          initial=None, initial_nodes=[10 + p[0] for p in mesh["nodes"]])
        verdict = check([cert], CHECKER)[0]
        self.assertTrue(verdict.ok, verdict.error)

    def test_bound_is_the_one_of_the_checker(self):
        """A tol a little smaller than the one proposed is refused: the two programs agree."""
        cert = self.small()
        cert["tol"] = str(read_fraction(cert["tol"]) * F(99999, 100000))
        self.refused(cert, "exceed tol")

    def test_steady(self):
        """Nothing changes: a linear temperature is exact at all times."""
        mesh, left, right = bar(2)
        problem = dict(mesh, m=5, a=1, f=0, fixed=[{"faces": left, "value": 0},
                                                   {"faces": right, "value": 8}],
                       initial_nodes=[8 * p[0] for p in mesh["nodes"]], times=[0, 1, 3])
        cert = tet_heat_certificate(U=tet_heat_fem(**problem), **problem)
        self.assertLess(read_fraction(cert["tol"]), F(1, 1000))
        self.assertTrue(check([cert], CHECKER)[0].ok)

    def test_wrong_certificates(self):
        good = self.small()

        def edit(change):
            cert = copy.deepcopy(good)
            change(cert)
            return cert
        self.refused(edit(lambda c: c["u"][1].__setitem__(-1, 99)), "")
        self.refused(edit(lambda c: c["flow"][1][0].__setitem__(0, 7)), "start of step 1")
        self.refused(edit(lambda c: c["flowEnd"][0][0].__setitem__(0, 7)), "end of step 0")
        self.refused(edit(lambda c: c["times"].__setitem__(2, "1/20")), "must be after")
        self.refused(edit(lambda c: c["times"].__setitem__(0, "1/20")), "must be 0")
        self.refused(edit(lambda c: c.update(m=3)), "balance")
        self.refused(edit(lambda c: c.update(m=0)), "m: must be above 0")
        self.refused(edit(lambda c: c.update(initial=50)), "exceed tol")
        self.refused(edit(lambda c: c.pop("initial")), "initial")
        self.refused(edit(lambda c: c["factor"].__setitem__(1, 2)), "balance")
        self.refused(edit(lambda c: c["goals"][0].update(hi=c["goals"][0]["lo"])), "too narrow")
        self.refused(edit(lambda c: c["goals"][0].update(last=3)), "first")


class Producer(unittest.TestCase):

    def test_times(self):
        t = heat_times(2, 3, growth=2)
        self.assertEqual((t[0], t[-1], len(t)), (0, 2, 4))
        self.assertAlmostEqual(float(t[1]), 2 / 7)

    def test_errors(self):
        mesh, left, _ = bar(2)
        problem = dict(mesh, m=1, a=1, f=0, fixed=[{"faces": left, "value": 0}],
                       U=[[0] * len(mesh["nodes"])] * 2)
        with self.assertRaisesRegex(ValueError, "start at 0"):
            tet_heat_certificate(times=[1, 2], initial=0, **problem)
        with self.assertRaisesRegex(ValueError, "either initial"):
            tet_heat_certificate(times=[0, 2], **problem)
        with self.assertRaisesRegex(ValueError, "one row of U per time"):
            tet_heat_certificate(times=[0, 1, 2], initial=0, **problem)


if __name__ == "__main__":
    unittest.main()
