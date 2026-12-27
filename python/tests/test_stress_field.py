"""Tests of the ``stress-field`` producer, and of the checker against principal stresses found
another way (Jacobi rotations in floating point) on random states and combinations."""

import itertools
import math
import os
import random
import sys
import tempfile
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (check, principal_stresses, stress_field_certificate,  # noqa: E402
                         stress_field_peak)

NATIVE = ROOT / ".lake" / "build" / "bin" / "englib-check"
CHECKER = os.environ.get("ENGLIB_CHECKER") or (str(NATIVE) if NATIVE.exists() else None)


def jacobi(xx, yy, zz, xy, yz, xz):
    """The eigenvalues of a symmetric matrix by Jacobi rotations, greatest first."""
    a = [[xx, xy, xz], [xy, yy, yz], [xz, yz, zz]]
    for _ in range(60):
        p, q = max(((0, 1), (0, 2), (1, 2)), key=lambda e: abs(a[e[0]][e[1]]))
        if abs(a[p][q]) < 1e-14:
            break
        t = 0.5 * math.atan2(2 * a[p][q], a[q][q] - a[p][p])
        c, s = math.cos(t), math.sin(t)
        for k in range(3):
            a[k][p], a[k][q] = c * a[k][p] - s * a[k][q], s * a[k][p] + c * a[k][q]
        for k in range(3):
            a[p][k], a[q][k] = c * a[p][k] - s * a[q][k], s * a[p][k] + c * a[q][k]
    return tuple(sorted((a[0][0], a[1][1], a[2][2]), reverse=True))


def use(criterion, limits, s):
    """The share of the limits from the eigenvalues of ``jacobi``."""
    a, b, c = jacobi(*s)
    mises = math.sqrt(((a - b) ** 2 + (b - c) ** 2 + (c - a) ** 2) / 2)
    return {"von-mises": lambda: mises / limits["limit"],
            "tresca": lambda: (a - c) / limits["limit"],
            "principal": lambda: max(0, a / limits["tension"], -c / limits["compression"]),
            "drucker-prager": lambda: max(0, limits["alpha"] * (a + b + c) + mises / math.sqrt(3))
            / limits["limit"]}[criterion]()


LIMITS = {"von-mises": {"limit": 1000}, "tresca": {"limit": 1000},
          "principal": {"tension": 700, "compression": 1500},
          "drucker-prager": {"alpha": 0.2, "limit": 1000}}


class StressField(unittest.TestCase):

    def test_principal_stresses(self):
        rng = random.Random(1)
        for _ in range(300):
            s = [rng.uniform(-9, 9) for _ in range(6)]
            for x, y in zip(principal_stresses(*s), jacobi(*s)):
                self.assertAlmostEqual(x, y, places=9)
        self.assertEqual(principal_stresses(2, 2, 2), (2, 2, 2))

    def test_the_certificate_is_exact(self):
        c = stress_field_certificate("tresca", {"a": ([[0.1, F(1, 3), 2]], (-1, 1.5))}, limit=5,
                                     components=("xx", "yy", "xy"), ids=[7], unit="MPa")
        row = c["cases"][0]["stress"][0]
        self.assertEqual(F(str(row[0])), F(0.1))         # the binary64 number, not 1/10
        self.assertEqual(F(str(row[1])), F(1, 3))
        self.assertEqual(c["ids"], [7])

    def test_wrong_limits(self):
        with self.assertRaises(ValueError):
            stress_field_certificate("tresca", {"a": [[0] * 6]}, tension=5)
        with self.assertRaises(ValueError):
            stress_field_certificate("rankine", {"a": [[0] * 6]}, limit=5)
        with self.assertRaises(ValueError):
            stress_field_certificate("tresca", {}, limit=5)

    @unittest.skipUnless(CHECKER, "needs the checker")
    def test_against_eigenvalues(self):
        """The peak of the checker is the greatest over all ends of the ranges, and no random
        combination inside them goes above it."""
        rng = random.Random(2)
        certs, truth = [], []
        for k in range(120):
            criterion = list(LIMITS)[k % 4]
            limits = LIMITS[criterion]
            n, m = rng.randint(1, 6), rng.randint(1, 4)
            # small integers often, so that zero stresses and equal principal stresses occur
            pick = (lambda: float(rng.randint(-2, 2) * 10)) if k % 3 == 0 else \
                (lambda: rng.uniform(-60, 60))
            cases = {}
            for i in range(m):
                lo = rng.choice([-1.5, 0.0, 1.0])
                hi = lo + rng.choice([0.0, 0.25, 2.0])
                cases[f"c{i}"] = ([[pick() for _ in range(6)] for _ in range(n)], (lo, hi))
            ends = max(use(criterion, limits, [sum(f * c[0][p][j] for f, c in
                                                   zip(fs, cases.values())) for j in range(6)])
                       for p in range(n)
                       for fs in itertools.product(*(c[1] for c in cases.values())))
            for _ in range(20):
                fs = [rng.uniform(*c[1]) for c in cases.values()]
                p = rng.randrange(n)
                s = [sum(f * c[0][p][j] for f, c in zip(fs, cases.values())) for j in range(6)]
                self.assertLessEqual(use(criterion, limits, s), ends + 1e-9)
            self.assertAlmostEqual(max(0, stress_field_peak(criterion, cases, **limits)[0]), ends,
                                   places=9)
            certs.append(stress_field_certificate(criterion, cases, **limits))
            truth.append(ends)
            # the same with a limit just below, and just above, the exact peak
            if ends > 0.01:
                for g in (0.99999, 1.00001):
                    scaled = {key: v if key == "alpha" else F(v) * F(ends) * F(g)
                              for key, v in limits.items()}
                    certs.append(stress_field_certificate(criterion, cases, **scaled))
                    truth.append(1 / g)
        for c, u, r in zip(certs, truth, check(certs, checker=CHECKER)):
            self.assertEqual(r.ok, u <= 1, (c["criterion"], u, r.error))
            if r.ok:
                got = float(r.raw["summary"].split("at most ")[1].split(" of the limit")[0])
                self.assertLessEqual(u, got + 1e-9)
                self.assertLess(got, u + 1.1e-6)

    @unittest.skipUnless(CHECKER, "needs the checker")
    def test_files(self):
        rng = random.Random(3)
        rows = [[rng.uniform(-60, 60) for _ in range(6)] for _ in range(500)]
        with tempfile.TemporaryDirectory() as tmp:
            a = stress_field_certificate("tresca", {"a": rows}, limit=300, directory=tmp)
            b = stress_field_certificate("tresca", {"a": rows}, limit=300)
            ra, rb = check([a, b], checker=CHECKER, base=tmp)
        self.assertTrue(ra.ok, ra.error)
        self.assertEqual(ra.raw["summary"], rb.raw["summary"])


if __name__ == "__main__":
    unittest.main()
