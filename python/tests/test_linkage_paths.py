"""Tests of the wanted paths and extreme values of the kind ``linkage``: the checker's answers
against closed formulas and against many sampled angles. They are left out where Englib is not
built."""

import copy
import math
import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (check, linkage_certificate, linkage_positions,  # noqa: E402
                         path_distance)

CHECKER = next((p for p in (ROOT / ".lake/build/bin/englib-check",) if p.exists()), None)
with_checker = unittest.skipUnless(CHECKER, "needs the checker")


def piston(crank, rod, beside, limits=(), paths=()) -> dict:
    """A slider-crank whose line lies ``beside`` the centre."""
    x = crank + math.sqrt(rod ** 2 - beside ** 2)
    return linkage_certificate(
        [{"name": "O", "fixed": [0, 0]}, {"name": "A", "around": "O", "at": [crank, 0]},
         {"name": "B", "start": [round(x, 6), beside]}],
        [("A", "B", rod)], start_within=0.01, steps=0, limits=limits, paths=paths,
        guides=[{"point": "B", "through": [0, beside], "direction": [1, 0]}])


def curve(paths=(), limits=()) -> dict:
    """A four-bar linkage with a point beside its coupler."""
    return linkage_certificate(
        [{"name": "A", "fixed": [0, 0]}, {"name": "D", "fixed": [7, 0]},
         {"name": "B", "around": "A", "at": [2, 0]}, {"name": "C", "start": [4.5, 4.33]},
         {"name": "P", "on": ["B", "C"], "at": [0.6, 0.5]}],
        [("B", "C", 5), ("C", "D", 5)], start_within=0.01, steps=0, paths=paths, limits=limits)


class Paths(unittest.TestCase):
    def test_distance(self):
        w = {"corners": [[0, 0], [4, 0], [4, 3]], "within": 1}
        self.assertAlmostEqual(path_distance(w, (2, 1), 17), 1)
        self.assertAlmostEqual(path_distance(w, (7, 7), 17), 5)
        w = {"corners": [[90, 0, 0], [180, 4, 0]], "within": 1}
        self.assertAlmostEqual(path_distance(w, (2, 1), 135), 1)
        self.assertAlmostEqual(path_distance(w, (2, 1), 495), 1)
        self.assertIsNone(path_distance(w, (2, 1), 200))

    @with_checker
    def test_curve(self):
        """The curve itself, drawn with 40 corners: refused a little below the largest distance,
        accepted a little above it."""
        places = [(a, p["P"]) for a, p in linkage_positions(curve(), 1440)]
        corners = [[round(x, 4) for x in p] for _, p in places[::36]]
        corners[-1] = corners[0]
        timed = [[a, *c] for (a, _), c in zip(places[::36], corners)]
        certs = []
        for cs in (corners, timed):
            w = {"name": "w", "point": "P", "corners": cs, "within": 1}
            far = max(path_distance(w, p, a) for a, p in places)
            self.assertGreater(far, 0.001)
            certs += [curve([{**w, "within": round(f * far, 7)}]) for f in (1.05, 0.95)]
        rs = check(certs, checker=CHECKER)
        self.assertEqual([r.ok for r in rs], [True, False] * 2, [str(r.error) for r in rs])

    @with_checker
    def test_ends_of_the_stroke(self):
        """Random slider-cranks: the ends of the stroke and their angles from the closed formula."""
        rng = random.Random(4)
        certs, want = [], []
        for _ in range(8):
            r = round(rng.uniform(1, 3), 2)
            rod = round(r * rng.uniform(1.6, 4), 2)
            e = round(rng.uniform(-0.4, 0.4) * r, 2)
            x = {"type": "position", "points": ["B"], "direction": [1, 0]}
            far, near = math.sqrt((rod + r) ** 2 - e ** 2), math.sqrt((rod - r) ** 2 - e ** 2)
            a = math.degrees(math.asin(e / (rod + r))) % 360
            b = 180 + math.degrees(math.asin(e / (rod - r)))
            a += 360 if a < 10 else 0
            t = 0.001 * r
            ends = lambda da, db, reach=0.0: [
                {**x, "name": "far", "max": round(far + t, 6), "reaches": round(far - t + reach, 6),
                 "between": [round(a + da, 3), round(a + da + 12, 3)]},
                {**x, "name": "near", "min": round(near - t, 6), "reaches": round(near + t, 6),
                 "between": [round(b + db, 3), round(b + db + 12, 3)]}]
            for limits, ok in ((ends(-6, -6), True), (ends(3, -6), False), (ends(-6, 3), False),
                               (ends(-6, -6, 1.5 * t), False)):
                certs.append(piston(r, rod, e, limits))
                want.append(ok)
        for r, ok, c in zip(check(certs, checker=CHECKER), want, certs):
            self.assertEqual(r.ok, ok, (r.error, c))

    @with_checker
    def test_an_extreme_angle(self):
        """The transmission angle is extreme at 0 and 180 degrees, by the law of cosines."""
        mu = {"type": "angle", "points": ["B", "C", "D"]}
        lo, hi = (math.degrees(math.acos((50 - d * d) / 50)) for d in (5, 9))
        good = [{**mu, "name": "least", "min": lo - 0.1, "reaches": lo + 0.1,
                 "between": [355, 365]},
                {**mu, "name": "greatest", "max": hi + 0.1, "reaches": hi - 0.1,
                 "between": [175, 185]}]
        good = [{k: round(v, 5) if isinstance(v, float) else v for k, v in x.items()} for x in good]
        bad = copy.deepcopy(good)
        bad[0]["between"], bad[1]["between"] = bad[1]["between"], bad[0]["between"]
        rs = check([curve(limits=good), curve(limits=bad)], checker=CHECKER)
        self.assertEqual([r.ok for r in rs], [True, False], [str(r.error) for r in rs])


if __name__ == "__main__":
    unittest.main()
