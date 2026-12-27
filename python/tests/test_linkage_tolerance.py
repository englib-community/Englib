"""Tests of the tolerances of the kind ``linkage``: the checker's answers against mechanisms drawn
at random within the tolerances. They are left out where Englib is not built."""

import copy
import math
import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (check, linkage_certificate, linkage_positions,  # noqa: E402
                         linkage_variant)

CHECKER = next((p for p in (ROOT / ".lake/build/bin/englib-check",) if p.exists()), None)
with_checker = unittest.skipUnless(CHECKER, "needs the checker")


def four_bar(a, b, c, d, t, limits=()) -> dict:
    """Pivots ``d`` apart, crank ``a``, coupler ``b``, rocker ``c``; tolerance ``t`` on all."""
    s = d - a
    x = (b * b - c * c + s * s) / (2 * s)
    return linkage_certificate(
        [{"name": "A", "fixed": [0, 0]}, {"name": "D", "fixed": [d, 0], "tolerance": t},
         {"name": "B", "around": "A", "at": [a, 0], "tolerance": t},
         {"name": "C", "start": [round(a + x, 6), round(math.sqrt(b * b - x * x), 6)]}],
        [{"from": "B", "to": "C", "length": b, "tolerance": t},
         {"from": "C", "to": "D", "length": c, "tolerance": t}],
        start_within=round(d / 5, 3), limits=limits, steps=0)


class Tolerances(unittest.TestCase):
    def test_variant(self):
        c = four_bar(1, 5, 5, 7, 0.1)
        v = linkage_variant(c, lambda: 1)
        self.assertEqual(v["links"][0], {"from": "B", "to": "C", "length": 5.1})
        self.assertEqual(v["points"][2]["at"], [1.1, 0.0])
        self.assertNotIn("tolerance", str(v))

    @with_checker
    def test_against_random_mechanisms(self):
        """The end of the rocker: no mechanism within the tolerances passes an accepted limit, and a
        limit that some mechanism passes is refused."""
        rng = random.Random(11)
        certs, want = [], []
        while len(certs) < 12:
            a, b, c, d = (round(rng.uniform(1, 10), 2) for _ in range(4))
            if not (a < 0.7 * min(b, c, d) and a + d < 0.85 * (b + c)
                    and abs(b - c) < 0.6 * (d - a)
                    and b * b + c * c - (d - a) ** 2 < 2 * b * c * math.cos(math.radians(35))):
                continue
            t = round(a * rng.choice([0.001, 0.004]), 4)
            cert = four_bar(a, b, c, d, t)
            xs = [p["C"][0] for _, p in linkage_positions(cert, 360)]
            top = max(xs)
            worst = max(p["C"][0] for _ in range(60) for _, p in linkage_positions(
                linkage_variant(cert, lambda: rng.choice([-1, 1])), 120))
            self.assertGreater(worst, top)
            for f, ok in ((1.6, True), (0.9, False)):
                certs.append({**copy.deepcopy(cert), "limits": [
                    {"name": "x", "type": "position", "points": ["C"], "direction": ["1", "0"],
                     "max": round(top + f * (worst - top), 8)}]})
                want.append(ok)
        for r, ok, c in zip(check(certs, checker=CHECKER), want, certs):
            self.assertEqual(r.ok, ok, (r.error, c))

    @with_checker
    def test_near_the_limit_of_turning(self):
        """Shortest and longest link add up to 0.05 less than the others: with 0.02 on each of the
        four, some mechanism within the tolerances blocks."""
        self.assertTrue(check([four_bar(2, 4, 4.05, 6, 0)], checker=CHECKER)[0].ok)
        self.assertFalse(check([four_bar(2, 4, 4.05, 6, 0.02)], checker=CHECKER)[0].ok)

    @with_checker
    def test_malformed(self):
        good = four_bar(1, 5, 5, 7, 0.01)
        cases = [(("points", 1), {"tolerance": -1}), (("points", 2), {"tolerance": 1}),
                 (("points", 3), {"tolerance": 0.1}), (("links", 0), {"tolerance": -0.1}),
                 (("links", 0), {"tolerance": 5}), (("links", 0), {"tolerance": "wide"})]
        certs = [good]
        for (group, i), change in cases:
            c = copy.deepcopy(good)
            c[group][i].update(change)
            certs.append(c)
        rs = check(certs, checker=CHECKER)
        self.assertTrue(rs[0].ok, rs[0].error)
        for c, r in zip(cases, rs[1:]):
            self.assertFalse(r.ok, c)


if __name__ == "__main__":
    unittest.main()
