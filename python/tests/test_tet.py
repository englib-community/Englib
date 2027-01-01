"""``tet-error``: finite elements on tetrahedra, against problems with a known solution."""

import copy
import math
import sys
import tempfile
import unittest
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from englib_cert import (ENGLIB_HOME, check, inp_tetrahedra, read_fraction,  # noqa: E402
                         tet_error_certificate, tet_fem, tet_film, tet_goal, tet_grid, tet_orient,
                         tet_spread)
from englib_cert.tet import _FACE, _normals, _points, _six_volumes  # noqa: E402


CHECKER = ENGLIB_HOME / ".lake" / "build" / "bin" / "englib-check"


def bar(n, inside=None, width=2):
    """A bar from ``x = 0`` to ``x = 1``: its mesh, and the faces at both ends."""
    xs = [F(i, n) for i in range(n + 1)]
    ys = [F(i, n) for i in range(width + 1)]
    nodes, tets, surface = tet_grid(xs, ys, ys, inside)

    def at(v):
        return [(k, i) for k, i in surface if all(nodes[tets[k][j]][0] == v for j in _FACE[i])]
    return dict(nodes=nodes, tetrahedra=tets), at(0), at(1)


def energy_error(mesh, U, slope, value, a, c):
    """The true energy of the error, for a solution that depends on ``x`` alone."""
    total = 0.0
    for t in mesh["tetrahedra"]:
        Q = [tuple(float(v) for v in mesh["nodes"][nd]) for nd in t]
        u, J = [float(U[nd]) for nd in t], _six_volumes(Q)
        g = [-sum(u[i] * v[j] for i, v in enumerate(_normals(Q))) / J for j in range(3)]
        for lam, w in _points():
            x = sum(lm * q[0] for lm, q in zip(lam, Q))
            total += J * w * (a * ((slope(x) - g[0]) ** 2 + g[1] ** 2 + g[2] ** 2)
                              + c * (value(x) - sum(lm * v for lm, v in zip(lam, u))) ** 2)
    return math.sqrt(total)


ONE = math.cosh(0.5)
#: name: (f, c, flow in at x = 1 per area or None (then u = 0 there), u, u')
CASES = {
    "load": (2, 0, None, lambda x: x * (1 - x), lambda x: 1 - 2 * x),
    "inflow": (2, 0, 3, lambda x: 5 * x - x * x, lambda x: 5 - 2 * x),
    "absorption": (1, 1, None, lambda x: 1 - math.cosh(x - 0.5) / ONE,
                   lambda x: -math.sinh(x - 0.5) / ONE),
}


def small():
    mesh, left, right = bar(2)
    problem = dict(mesh, a=2, f=1, fixed=[{"faces": left, "value": 20}],
                   inflow=tet_spread(faces=right, total=3, **mesh))
    cert = tet_error_certificate(U=tet_fem(**problem), **problem)
    return tet_goal(cert, face_weight=tet_spread(faces=right, total=1, **mesh)), right


def two_boxes(shift):
    """Two unit boxes side by side, meshed one by one: the second starts at ``x = shift`` and is
    cut finer, so the faces between them never match."""
    n1, t1, s1 = tet_grid([0, 1], [0, 1], [0, 1])
    half = [0, F(1, 2), 1]
    n2, t2, s2 = tet_grid([shift, shift + 1], half, half)
    nodes = n1 + n2
    tets = t1 + [[v + len(n1) for v in t] for t in t2]
    surface = s1 + [(k + len(t1), i) for k, i in s2]
    fixed = [{"faces": surface, "value": 1}]
    return tet_error_certificate(nodes=nodes, tetrahedra=tets, a=1, f=0, fixed=fixed,
                                 U=[1] * len(nodes), tol=1)


@unittest.skipUnless(CHECKER.exists(), "needs lake build englib-check")
class Checked(unittest.TestCase):
    """What the checker accepts and refuses."""

    def refused(self, cert, word):
        verdict = check([cert], CHECKER)[0]
        self.assertFalse(verdict.ok)
        self.assertIn(word, verdict.error)

    def known_solution(self, name):
        f, c, q, u, du = CASES[name]
        last = None
        for n in (2, 4):
            mesh, left, right = bar(n)
            area = F(2, n) ** 2
            fixed = [{"faces": left + ([] if q else right), "value": 0}]
            inflow = tet_spread(faces=right, total=q * area, **mesh) if q else {}
            problem = dict(mesh, a=1, f=f, c=c, fixed=fixed, inflow=inflow)
            U = tet_fem(**problem)
            cert = tet_error_certificate(U=U, **problem)
            if q:
                cert = tet_goal(cert, face_weight=tet_spread(faces=right, total=1, **mesh))
                want = u(1)
            else:
                many = len(mesh["tetrahedra"])
                vol = [_six_volumes([mesh["nodes"][v] for v in t]) / 6 for t in mesh["tetrahedra"]]
                cert = tet_goal(cert, weight=[1 / sum(vol)] * many)
                want = 1 / 6 if name == "load" else 1 - 2 * math.tanh(0.5)
            verdict = check([cert], CHECKER)[0]
            self.assertTrue(verdict.ok, verdict.error)
            # Per area, since the bar gets thinner; the bound holds and is not far from the truth.
            true = energy_error(mesh, U, du, u, 1, c) / math.sqrt(area)
            tol = float(read_fraction(cert["tol"])) / math.sqrt(area)
            self.assertTrue(true <= tol <= 2 * true + 1e-6)
            self.assertTrue(last is None or tol < 0.6 * last)
            last = tol
            self.assertTrue(read_fraction(cert["goal"]["lo"]) <= want + 1e-9)
            self.assertTrue(read_fraction(cert["goal"]["hi"]) >= want - 1e-9)

    def test_known_solutions(self):
        for name in CASES:
            with self.subTest(name):
                self.known_solution(name)

    def test_wall_and_air(self):
        """A wall with one side at 100 and the other in air at 20: the solution is linear, and the
        flow is the difference over the sum of the two resistances."""
        mesh, left, right = bar(2)
        a, film = 3, 2
        problem = dict(mesh, a=a, f=0, fixed=[{"faces": left, "value": 100}],
                       exchange=tet_film(faces=right, film=film, outside=20, **mesh))
        cert = tet_error_certificate(U=tet_fem(**problem), **problem)
        cert = tet_goal(cert, face_weight=tet_spread(faces=right, total=1, **mesh))
        verdict = check([cert], CHECKER)[0]
        self.assertTrue(verdict.ok, verdict.error)
        self.assertLess(read_fraction(cert["tol"]), F(1, 1000))
        flow = F(80) / (F(1, a) + F(1, film))
        lo, hi = (read_fraction(cert["goal"][e]) for e in ("lo", "hi"))
        self.assertTrue(lo <= 20 + flow / film <= hi)
        self.assertLess(hi - lo, F(1, 1000))

        def edit(change):
            bad = copy.deepcopy(cert)
            change(bad)
            return bad
        self.refused(edit(lambda c: c["exchange"][0].update(outside=90)), "exceed tol")
        self.refused(edit(lambda c: c["exchange"][0].update(value="-1/10")), "above 0")
        self.refused(edit(lambda c: c["exchange"].pop()), "listed neither")
        self.refused(edit(lambda c: c["insulated"].append(c["exchange"][0]["face"])), "twice")

    def test_only_air(self):
        """A bar with no fixed face: heat made inside leaves into the air at both ends. The solution
        is ``u = f / (2 h) + f x (1 - x) / (2 a)``; the energy of the error with the exchange."""
        last = None
        for n in (2, 4):
            mesh, left, right = bar(n)
            area = F(2, n) ** 2
            problem = dict(mesh, a=1, f=2, fixed=[],
                           exchange=tet_film(faces=left + right, film=4, outside=0, **mesh))
            U = tet_fem(**problem)
            cert = tet_error_certificate(U=U, **problem)
            many = len(mesh["tetrahedra"])
            cert = tet_goal(cert, weight=[1 / area] * many)
            verdict = check([cert], CHECKER)[0]
            self.assertTrue(verdict.ok, verdict.error)
            inside = energy_error(mesh, U, lambda x: 1 - 2 * x, lambda x: 0, 1, 0)
            tol = float(read_fraction(cert["tol"]))
            self.assertTrue(inside <= tol * (1 + 1e-9))
            self.assertLess(tol, 2.5 * inside)
            self.assertTrue(last is None or tol / float(area) ** 0.5 < 0.6 * last)
            last = tol / float(area) ** 0.5
            lo, hi = (read_fraction(cert["goal"][e]) for e in ("lo", "hi"))
            self.assertTrue(lo <= F(1, 4) + F(1, 6) <= hi)

    def test_wrong_certificates(self):
        good, right = small()
        self.assertTrue(check([good], CHECKER)[0].ok)

        def edit(change):
            cert = copy.deepcopy(good)
            change(cert)
            return cert
        self.refused(edit(lambda c: c.update(tol="1/1000000")), "exceed tol")
        self.refused(edit(lambda c: c["flow"][0].__setitem__(0, 7)), "balance")
        self.refused(edit(lambda c: c["insulated"].pop()), "listed neither")
        self.refused(edit(lambda c: c["insulated"].append(c["insulated"][0])), "listed twice")
        self.refused(edit(lambda c: c["fixed"][0].update(value=21)), "fixed face")
        self.refused(edit(lambda c: c["inflow"][0].update(value=9)), "inflow")
        self.refused(edit(lambda c: c["goal"].update(hi=c["goal"]["lo"])), "")
        t = good["tetrahedra"][0]
        turned = [t[1], t[0], t[2], t[3]]
        self.refused(edit(lambda c: c["tetrahedra"].__setitem__(0, turned)), "exchange")

    def test_overlap_and_hidden_crack(self):
        self.assertTrue(check([two_boxes(F(3, 2))], CHECKER)[0].ok)
        self.refused(two_boxes(F(1, 2)), "overlap")
        self.refused(two_boxes(F(1)), "hidden crack")

    def test_mesh_from_an_input_file(self):
        mesh, left, right = bar(3)
        # the file names a face by a label: S1 to S4 are opposite corners 4, 3, 1 and 2
        label = {3: "S1", 2: "S2", 0: "S3", 1: "S4"}
        lines = ["*NODE"]
        lines += [", ".join([str(i + 1), *(str(float(x)) for x in p)])
                  for i, p in enumerate(mesh["nodes"])]
        lines += ["*ELEMENT, TYPE=DC3D4, ELSET=BODY"]
        lines += [", ".join(str(v) for v in [k + 1, *(a + 1 for a in t)])
                  for k, t in enumerate(mesh["tetrahedra"])]
        for name, faces in (("COLD", left), ("HOT", right)):
            lines += [f"*SURFACE, NAME={name}"] + [f"{k + 1}, {label[i]}" for k, i in faces]
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "bar.inp"
            path.write_text("\n".join(lines) + "\n")
            m = inp_tetrahedra(path)
        self.assertEqual(m["surfaces"], {"COLD": sorted(left), "HOT": sorted(right)})
        mesh = {k: m[k] for k in ("nodes", "tetrahedra")}
        problem = dict(mesh, a=2, f=1, fixed=[{"faces": m["surfaces"]["COLD"], "value": 0}],
                       inflow=tet_spread(faces=m["surfaces"]["HOT"], total=5, **mesh))
        verdict = check([tet_error_certificate(U=tet_fem(**problem), **problem)], CHECKER)[0]
        self.assertTrue(verdict.ok, verdict.error)


class Producer(unittest.TestCase):
    """Without the checker."""

    def test_producer_errors(self):
        mesh, left, right = bar(2)
        U = [0] * len(mesh["nodes"])
        with self.assertRaisesRegex(ValueError, "at least one face"):
            tet_error_certificate(U=U, a=1, f=0, fixed=[], **mesh)
        with self.assertRaisesRegex(ValueError, "two of fixed"):
            tet_error_certificate(U=U, a=1, f=0, fixed=[{"faces": left, "value": 0}],
                                  inflow={left[0]: 1}, **mesh)
        flipped = [[t[1], t[0], t[2], t[3]] for t in mesh["tetrahedra"]]
        with self.assertRaisesRegex(ValueError, "tet_orient"):
            tet_error_certificate(U=U, a=1, f=0, fixed=[{"faces": left, "value": 0}],
                                  nodes=mesh["nodes"], tetrahedra=flipped)
        self.assertTrue(all(_six_volumes([mesh["nodes"][v] for v in t]) > 0
                            for t in tet_orient(mesh["nodes"], flipped)))

    def test_spread_is_exact(self):
        mesh, _, right = bar(3)
        self.assertEqual(sum(tet_spread(faces=right, total=F(1, 3), **mesh).values()), F(1, 3))


if __name__ == "__main__":
    unittest.main()
