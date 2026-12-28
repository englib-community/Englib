"""Tests of the kind ``linkage-forces``: the producer against the formulas of the slider-crank and
the balance of energy, and the checker's answers against the producer on random mechanisms. The
tests with the checker are left out where Englib is not built."""

import copy
import math
import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import check, linkage_forces, linkage_forces_certificate  # noqa: E402

CHECKER = next((p for p in (ROOT / ".lake/build/bin/englib-check",) if p.exists()), None)
with_checker = unittest.skipUnless(CHECKER, "needs the checker")

BIG = 1e12


def answers(certs) -> list:
    return check(certs, checker=CHECKER)


def slider_crank(r, rod, bodies, limits, speed=100, offset=0, **more) -> dict:
    """A slider-crank whose guide lies ``offset`` above the centre."""
    return linkage_forces_certificate(
        [{"name": "O", "fixed": [0, 0]}, {"name": "A", "around": "O", "at": [r, 0]},
         {"name": "B", "start": [round(r + math.sqrt(rod ** 2 - offset ** 2), 6), offset]}],
        [("A", "B", rod)], bodies, speed, limits, unit="rad/s", steps=0, start_within=0.001,
        guides=[{"point": "B", "through": [0, offset], "direction": [1, 0]}], **more)


def parts(crank=None, rod=None, piston=None) -> list:
    return [{"name": "crank", "points": ["O", "A"], **(crank or {})},
            {"name": "rod", "points": ["A", "B"], **(rod or {})},
            {"name": "piston", "slides": "B", **(piston or {})}]


PIN = {"name": "pin", "type": "pin-force", "body": "rod", "point": "A", "max": BIG}
TORQUE = {"name": "torque", "type": "torque", "min": -BIG, "max": BIG}


def piston(r, rod, w, t):
    """Velocity and acceleration of the piston of a slider-crank, from its closed formula."""
    s, c = math.sin(t), math.cos(t)
    q = math.sqrt(rod ** 2 - r ** 2 * s ** 2)
    v = -r * s - r ** 2 * s * c / q
    a = -r * c - r ** 2 * (c * c - s * s) / q - r ** 4 * s * s * c * c / q ** 3
    return v * w, a * w * w


class Producer(unittest.TestCase):
    def test_piston_formula(self):
        """One moving mass and a constant push: acceleration, pin force and torque."""
        r, rod, w, m, F = 0.05, 0.17, 130, 1.4, -700
        c = slider_crank(r, rod, parts(piston={"mass": m}), [
            PIN, TORQUE, {"name": "v", "type": "speed", "point": "B", "max": BIG},
            {"name": "a", "type": "acceleration", "point": "B", "max": BIG}], w,
            loads=[{"body": "piston", "force": [F, 0]}])
        for angle, x in linkage_forces(c, 36):
            t = math.radians(angle)
            v, a = piston(r, rod, w, t)
            along = m * a - F
            beta = math.asin(r * math.sin(t) / rod)
            self.assertAlmostEqual(x["limits"]["v"], abs(v), 5)
            self.assertLess(abs(x["limits"]["a"] - abs(a)), 1e-3)
            self.assertLess(abs(x["limits"]["pin"] - abs(along) / math.cos(beta)), 1e-2)
            self.assertLess(abs(x["torque"] - along * v / w), 1e-3)

    def test_energy(self):
        """At a constant speed, the work of the motor over a turn is minus that of the loads."""
        table = [(0, 1), (100, 0.2), (180, 0), (300, 0.5), (300, 2), (360, 1)]
        c = slider_crank(0.05, 0.17, parts(
            {"mass": 1, "centre": [0.01, 0.02], "inertia": 0.01},
            {"mass": 0.5, "centre": [0.4, 0.05], "inertia": 0.002}, {"mass": 1.4}),
            [PIN], 130, offset=0.02, gravity=(0, -9.81),
            loads=[{"body": "piston", "force": [-900, 30], "table": table}])
        n = 1440
        motor = load = 0.0
        rows = linkage_forces(c, n)
        size = 0.0
        for (angle, x), (after, y) in zip(rows, rows[1:]):
            # Between two samples, so that the jump of the load is never sampled.
            mid = (angle + after) / 2
            i = next(i for i in range(5) if table[i][0] <= mid <= table[i + 1][0]
                     and table[i][0] < table[i + 1][0])
            (a, u), (b, v) = table[i], table[i + 1]
            f = u + (v - u) * (mid - a) / (b - a)
            t = math.radians(mid)
            q = math.sqrt(0.17 ** 2 - (0.05 * math.sin(t) - 0.02) ** 2)
            step = -0.05 * math.sin(t) - (0.05 * math.sin(t) - 0.02) * 0.05 * math.cos(t) / q
            load += -900 * f * step * 2 * math.pi / n
            motor += (x["torque"] + y["torque"]) / 2 * 2 * math.pi / n
            size += abs(x["torque"]) * 2 * math.pi / n
        self.assertGreater(abs(load), 1)
        self.assertLess(abs(motor + load), 0.004 * size)

    def test_a_broken_limit(self):
        c = slider_crank(0.05, 0.2, parts(piston={"mass": 2}), [{**PIN, "max": 1249}])
        self.assertEqual(c["kind"], "linkage-forces")
        with self.assertRaisesRegex(ValueError, "broken"):
            linkage_forces_certificate(
                c["points"], c["links"], c["bodies"], 100, c["forceLimits"], unit="rad/s",
                guides=c["guides"], start_within=0.001)


def crank_rocker(rng) -> dict:
    """A random crank-rocker, with masses on all its bodies."""
    while True:
        a, b, c, d = (round(rng.uniform(0.05, 0.4), 3) for _ in range(4))
        if a < min(b, c, d) and a + d < 0.93 * (b + c) and abs(b - c) < 0.9 * (d - a):
            break
    t = d - a
    x = (b * b - c * c + t * t) / (2 * t)
    y = math.sqrt(b * b - x * x)
    mass = lambda: {"mass": round(rng.uniform(0.2, 3), 3), "inertia": round(
        rng.uniform(0.001, 0.02), 5)}
    place = lambda: [round(rng.uniform(0, 1), 3), round(rng.uniform(-0.3, 0.3), 3)]
    return linkage_forces_certificate(
        [{"name": "O", "fixed": [0, 0]}, {"name": "D", "fixed": [d, 0]},
         {"name": "A", "around": "O", "at": [a, 0]},
         {"name": "B", "start": [round(a + x, 6), round(y, 6)]}],
        [("A", "B", b), ("B", "D", c)],
        [{"name": "crank", "points": ["O", "A"], **mass(), "centre": [round(a / 2, 4), 0]},
         {"name": "coupler", "points": ["A", "B"], **mass(), "centre": place()},
         {"name": "rocker", "points": ["D", "B"], **mass(), "centre": place()}],
        (round(rng.uniform(1, 15), 2), round(rng.uniform(15, 40), 2)),
        [{"name": "pin", "type": "pin-force", "body": "rocker", "point": "D", "max": BIG}, TORQUE,
         {"name": "turn", "type": "turning-acceleration", "body": "rocker", "max": BIG}],
        gravity=(0, -9.81), unit="rad/s", steps=0, start_within=0.001,
        loads=[{"body": "rocker", "moment": round(rng.uniform(-20, 20), 2)}])


class Checker(unittest.TestCase):
    @with_checker
    def test_random_mechanisms(self):
        """Each limit in turn, 1% above and 1% below the largest of 720 angles at both speeds."""
        rng = random.Random(5)
        certs, want = [], []
        for k in range(8):
            if k % 2:
                c = crank_rocker(rng)
            else:
                r = round(rng.uniform(0.02, 0.06), 3)
                place = [round(rng.uniform(0.1, 0.8), 3), round(rng.uniform(-0.1, 0.1), 3)]
                c = slider_crank(
                    r, round(r * rng.uniform(2, 5), 3),
                    parts({"mass": 1, "centre": [-0.01, 0.003], "inertia": 0.001},
                          {"mass": 0.4, "centre": place, "inertia": 0.0008}, {"mass": 0.7}),
                    [PIN, TORQUE, {"name": "wall", "type": "guide-force", "body": "piston",
                                   "max": BIG}],
                    (50, round(rng.uniform(60, 200), 1)), offset=round(rng.uniform(0, 0.01), 4),
                    loads=[{"body": "piston", "force": [-500, 0], "table": [
                        (0, 1), (round(rng.uniform(30, 90), 1), 0), (180, 0), (360, 1)]}])
            seen = [x["limits"] for v in c["speed"] for _, x in linkage_forces(c, 720, v)]
            i = rng.randrange(3)
            top = max(abs(x[c["forceLimits"][i]["name"]]) for x in seen)
            for f, ok in ((1.01, True), (0.99, False)):
                c2 = copy.deepcopy(c)
                q = {**c2["forceLimits"][i], "max": round(f * top, 6)}
                if "min" in q:
                    q["min"] = -q["max"]
                c2["forceLimits"] = [q]
                certs.append(c2)
                want.append(ok)
        for r, ok, c in zip(answers(certs), want, certs):
            self.assertEqual(r.ok, ok, (r.error, c))
            if not ok:
                self.assertIn("broken", str(r.error))

    @with_checker
    def test_malformed(self):
        good = slider_crank(0.05, 0.2, parts(piston={"mass": 2}), [{**PIN, "max": 1300}])
        bs = good["bodies"]
        pin = good["forceLimits"][0]
        body = lambda i, **c: {"bodies": bs[:i] + [{**bs[i], **c}] + bs[i + 1:]}
        push = {"body": "piston", "force": [1, 0]}
        cases = [
            {"bodies": []}, {"bodies": bs[:2]}, {"bodies": bs[1:]}, {"bodies": bs + bs[:1]},
            body(1, points=["B"]), body(1, points=["O", "B"]), body(2, slides="A"),
            body(2, mass=-2), body(2, mass=0), body(1, mass=1, inertia=-1), body(1, name=""),
            {"links": [{"from": "A", "to": "B", "length": 0}]}, {"unit": "km/h"},
            {"speed": [0, 0]}, {"speed": [100, 50]}, {"speed": [100]},
            {"turn": {"from": 0, "to": 180}}, {"forceLimits": []},
            {"forceLimits": [{**pin, "body": "crankshaft"}]},
            {"forceLimits": [{**pin, "point": "O"}]}, {"forceLimits": [{**pin, "type": "heat"}]},
            {"forceLimits": [{k: v for k, v in pin.items() if k != "max"}]},
            {"loads": [{"body": "piston"}]}, {"loads": [{**push, "at": "O"}]},
            {"loads": [{**push, "table": [[0, 1], [180, 1]]}]},
            {"loads": [{**push, "table": [[0, 1], [200, 1], [100, 1], [360, 1]]}]},
            {"loads": [{**push, "body": "gas"}]},
        ]
        rs = answers([good] + [{**copy.deepcopy(good), **c} for c in cases])
        self.assertTrue(rs[0].ok, rs[0].error)
        for c, r in zip(cases, rs[1:]):
            self.assertFalse(r.ok, c)


if __name__ == "__main__":
    unittest.main()
