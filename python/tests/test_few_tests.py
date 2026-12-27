"""Tests of the ``few-tests-validation`` producer (pure Python, no checker needed)."""

import itertools
import json
import math
import random
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (FewTestsContradiction, FewTestsNotShown, few_tests_bounds,  # noqa: E402
                         few_tests_certificate, few_tests_plan, few_tests_range)


def q(v):
    return F(v) if isinstance(v, str) else F(repr(v)) if isinstance(v, float) else F(v)


def rise(s, h):
    a, b = s
    if h == 0:
        return 0
    m = b if h > 0 else a
    return math.inf if m is None else m * h


def replay(cert):
    """The rules of the checker, written apart from the producer: every cell is proved."""
    slopes = [(q(i["minSlope"]) if "minSlope" in i else None,
               q(i["maxSlope"]) if "maxSlope" in i else None) for i in cert["inputs"]]
    cells = 0
    for side, sign in (("high", 1), ("low", -1)):
        if side + "Proof" not in cert:
            continue
        E = cert.get("maxError")
        H = q(E) if E is not None else sign * q(cert[side])
        s = slopes if sign > 0 else [(None if b is None else -b, None if a is None else -a)
                                     for a, b in slopes]
        nodes = iter(cert[side + "Proof"])

        def walk(cell):
            n = next(nodes)
            if isinstance(n, list):
                j, v = n[0], q(n[1])
                a, b = cell[j]
                assert a <= v <= b
                return walk(cell[:j] + [(a, v)] + cell[j + 1:]) + \
                    walk(cell[:j] + [(v, b)] + cell[j + 1:])
            t = cert["tests"][n]
            m, u = q(t["measured"]), q(t["uncertainty"])
            if E is not None:
                m, u = q(t["predicted"]) - m, u + q(t.get("predictedUncertainty", 0))
            lo, hi = t.get("from", t["at"]), t.get("to", t["at"])
            for (p, r), sl, a, b in zip(cell, s, lo, hi):
                m += sign * max(rise(sl, p - q(b)), rise(sl, r - q(a)))
            assert sign * m + u <= H, (cell, n)
            return 1
        cells += walk([(q(i["low"]), q(i["high"])) for i in cert["inputs"]])
        assert next(nodes, None) is None
    return cells


def random_case(rng):
    """Inputs, and tests that agree with some function with the slopes."""
    n = rng.randint(1, 3)
    inputs, lines = [], []
    for j in range(n):
        lo = F(rng.randint(-3, 3))
        a, b = sorted(F(rng.randint(-4, 4), rng.choice([1, 2])) for _ in range(2))
        i = {"name": f"x{j}", "low": lo, "high": lo + rng.randint(1, 4)}
        free = rng.choice(["", "", "min", "max"])
        if free != "min":
            i["minSlope"] = a
        if free != "max":
            i["maxSlope"] = b
        inputs.append(i)
        lines.append((a, b))

    def f(x):
        """Slope b until a kink, then a (or the other way): within the slopes."""
        out = F(0)
        for (a, b), v, k, up in zip(lines, x, kinks, ups):
            out += (b if (v < k) == up else a) * (v - k)
        return out
    kinks = [i["low"] + (i["high"] - i["low"]) * F(rng.randint(0, 4), 4) for i in inputs]
    ups = [rng.random() < 0.5 for _ in inputs]
    tests = []
    for _ in range(rng.randint(1, 5)):
        x = [rng.choice([i["low"], i["high"],
                         i["low"] + (i["high"] - i["low"]) * F(rng.randint(-2, 12), 10)])
             for i in inputs]
        u = F(rng.randint(0, 3), 10)
        t = {"at": x, "measured": f(x) + u * rng.choice([-1, 0, 1]), "uncertainty": u}
        if rng.random() < 0.2:
            d = F(1, 10)
            t["from"], t["to"] = [v - d for v in x], [v + d for v in x]
        tests.append(t)
    return inputs, tests, f


def grid(inputs, m=4):
    return itertools.product(*[[i["low"] + (i["high"] - i["low"]) * F(k, m) for k in range(m + 1)]
                               for i in inputs])


class FewTests(unittest.TestCase):
    def test_random(self):
        """The bounds hold for the true function, are close to the best ones, and are certified; just
        inside them, the producer finds a point where the claim breaks."""
        rng = random.Random(7)
        seen = {"proved": 0, "endless": 0, "refused": 0}
        for _ in range(60):
            inputs, tests, f = random_case(rng)
            low, high = few_tests_bounds(inputs, tests)
            most = least = None
            for x in grid(inputs):
                a, b = few_tests_range(inputs, tests, x)
                self.assertTrue(low <= a <= f(x) <= b <= high)
                most = b if most is None else max(most, b)
                least = a if least is None else min(least, a)
            for name, v in (("high", high), ("low", low)):
                if math.isinf(v):
                    seen["endless"] += 1
                    with self.assertRaises(FewTestsNotShown) as e:
                        few_tests_certificate(inputs, tests, **{name: 0})
                    self.assertEqual(e.exception.value, math.inf)
                    continue
                spread = F(1, 50) * max(1, abs(q(v)))
                ok = q(v) + spread if name == "high" else q(v) - spread
                cert = few_tests_certificate(inputs, tests, **{name: ok})
                self.assertGreaterEqual(replay(cert), 1)
                seen["proved"] += 1
                bad = most - spread if name == "high" else least + spread
                with self.assertRaises(FewTestsNotShown) as e:
                    few_tests_certificate(inputs, tests, **{name: bad})
                x = e.exception
                r = few_tests_range(inputs, tests, x.point)
                self.assertEqual(x.value, r[1] if name == "high" else r[0])
                self.assertTrue(x.value > bad if name == "high" else x.value < bad)
                exact = not any("from" in t for t in tests)
                self.assertTrue(x.breaks or not exact)
                seen["refused"] += 1
        self.assertGreater(min(seen.values()), 10)

    def test_tight(self):
        """The best bound itself is proved in one input, where it is reached between the tests."""
        i = [{"name": "x", "low": 0, "high": 3, "minSlope": -1, "maxSlope": 1}]
        t = [{"at": [k], "measured": 0, "uncertainty": 0} for k in range(4)]
        self.assertEqual(replay(few_tests_certificate(i, t, high=0.5, low=-0.5)), 8)

    def test_contradiction(self):
        i = [{"name": "load", "low": 0, "high": 10, "minSlope": 0}]
        t = [{"at": [2], "measured": 5, "uncertainty": 0.1},
             {"at": [8], "measured": 4, "uncertainty": 0.1}]
        with self.assertRaises(FewTestsContradiction) as e:
            few_tests_certificate(i, t, low=0)
        self.assertEqual(sorted(e.exception.pair), [0, 1])
        # equal inputs, different results: true only because the inputs are uncertain
        t = [{"at": [5], "from": [4.9], "to": [5.1], "measured": v, "uncertainty": 0.1}
             for v in (5, 5.5)]
        i[0]["maxSlope"] = 5
        c = few_tests_certificate(i, t, high=40)
        self.assertLess(c["tests"][0]["at"][0], c["tests"][1]["at"][0])
        i[0]["maxSlope"] = 1
        with self.assertRaises(FewTestsContradiction):
            few_tests_certificate(i, t, high=40)

    def test_model_error(self):
        i = [{"name": "x", "low": 0, "high": 1, "minSlope": -1, "maxSlope": 1}]
        t = [{"at": [0.5], "measured": 10, "predicted": 10.25, "uncertainty": 0.1,
              "predictedUncertainty": 0.05}]
        self.assertEqual(replay(few_tests_certificate(i, t, max_error=0.9)), 2)
        with self.assertRaises(FewTestsNotShown) as e:
            few_tests_certificate(i, t, max_error=0.89)
        self.assertEqual((e.exception.side, e.exception.value), ("high", F(9, 10)))
        with self.assertRaises(ValueError):
            few_tests_certificate(i, [{k: t[0][k] for k in ("at", "measured", "uncertainty")}],
                                  max_error=1)

    def test_uncertain_inputs_and_trend(self):
        """A trend covers the end of the domain only if the test is surely beyond it."""
        i = [{"name": "load", "low": 0, "high": 10, "minSlope": 0}]
        t = {"at": [10], "from": [9.9], "to": [10.1], "measured": 5, "uncertainty": 0}
        with self.assertRaisesRegex(FewTestsNotShown, "beyond the end") as e:
            few_tests_certificate(i, [t], high=6)
        self.assertEqual(e.exception.point, [10])
        t.update({"at": [10.1], "from": [10], "to": [10.2]})
        self.assertEqual(few_tests_certificate(i, [t], high=6)["highProof"], [0])

    def test_groups(self):
        """Two quantities with one group between them: one input instead of three."""
        inputs = [{"name": "v", "units": "m/s", "low": 1, "high": 2},
                  {"name": "D", "units": "mm", "low": 100, "high": 200},
                  {"name": "nu", "units": "mm2/s", "low": 1, "high": 1}]
        g = [{"name": "Re", "exponents": {"v": 1, "D": 1, "nu": -1}, "maxSlope": 0,
              "minSlope": F(-1, 10 ** 6)}]
        t = [{"at": [1, 100, 1], "measured": 0.5, "uncertainty": 0.01}]
        c = few_tests_certificate(inputs, t, high=0.52, groups=g)
        self.assertEqual(c["highProof"], [0])
        with self.assertRaises(FewTestsNotShown) as e:
            few_tests_certificate(inputs, t, low=0.2, groups=g)
        x = e.exception
        self.assertEqual((x.point, x.value, x.breaks), ([400000], F(19, 100), True))
        for a, b in zip(x.inputs, [2, 200, 1]):
            self.assertAlmostEqual(a, b, 3)
        self.assertEqual(few_tests_range(inputs, t, [2, 200, 1], groups=g), (F(19, 100), F(51, 100)))

    def test_plans(self):
        """A plan proves the claim when each test gives what was predicted."""
        rng = random.Random(3)
        done = 0
        for _ in range(40):
            inputs, _, f = random_case(rng)
            u = F(1, 20)
            peak = max(f(x) for x in grid(inputs))
            for claim in ({"high": peak + rng.randint(1, 3)},
                          {"high": peak + 2, "low": min(f(x) for x in grid(inputs)) - 2}):
                p = few_tests_plan(inputs, **claim, uncertainty=u, limit=60,
                                   predicted=lambda x: f([q(v) for v in x]))
                if p.points is None:
                    continue
                tests = [{"at": x, "measured": f([q(float(v)) for v in x]), "uncertainty": u}
                         for x in p.points]
                try:
                    replay(few_tests_certificate(inputs, tests, **claim))
                    done += 1
                except FewTestsContradiction:
                    self.fail("the plan contradicts its own prediction")
        self.assertGreater(done, 40)

    def test_plan_counts(self):
        """The numbers of the table in ``docs/kinds/few-tests-validation.md``."""
        table = []
        for n in range(1, 7):
            level = [{"name": f"x{j}", "low": 0, "high": 1, "minSlope": -1, "maxSlope": 1}
                     for j in range(n)]
            trend = [{"name": f"x{j}", "low": 0, "high": 1, "minSlope": 0} for j in range(n)]
            p = few_tests_plan(level, max_error=0.25)
            t = few_tests_plan(trend, high=1, predicted=1)
            table.append((t.count, p.count, p.at_least))
            if p.points is not None and p.count <= 16:
                self.assertEqual(p.count, len(p.points))
                tests = [{"at": x, "measured": 0, "predicted": 0, "uncertainty": 0}
                         for x in p.points]
                replay(few_tests_certificate(level, tests, max_error=0.25))
        self.assertEqual(table, [(1, 2, 2), (1, 16, 8), (1, 216, 48), (1, 4096, 384),
                                 (1, 100000, 3840), (1, 2985984, 46080)])
        page = (ROOT / "docs" / "kinds" / "few-tests-validation.md").read_text(encoding="utf-8")
        for n, row in enumerate(table, 1):
            self.assertIn(f"| {n} | " + " | ".join(f"{v:,}" for v in row) + " |", page)

    def test_no_slope_at_all(self):
        i = [{"name": "x", "low": 0, "high": 1}]
        t = [{"at": [0], "measured": 0, "uncertainty": 0}]
        with self.assertRaisesRegex(ValueError, "no slope is limited"):
            few_tests_certificate(i, t, high=1)
        with self.assertRaisesRegex(ValueError, "no slope is limited"):
            few_tests_plan(i, high=1, predicted=0)

    def test_json(self):
        i = [{"name": "x", "low": 0, "high": "1/3", "minSlope": -1, "maxSlope": 1}]
        t = [{"at": ["1/6"], "measured": 0, "uncertainty": F(1, 7)}]
        c = json.loads(json.dumps(few_tests_certificate(i, t, high=1)))
        self.assertEqual((c["tests"][0]["uncertainty"], c["inputs"][0]["high"]), ("1/7", "1/3"))


if __name__ == "__main__":
    unittest.main()
