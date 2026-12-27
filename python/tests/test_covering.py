"""Tests of the ``covering-array`` producer (pure Python, no checker needed)."""

import itertools
import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import CoveringGap, covering_certificate, covering_plan  # noqa: E402


def holds(combo, test):
    return all(test[n] == v for n, v in combo.items())


def replay(cert):
    """The claim, by a plain search over every configuration (small cases only)."""
    names = [f["name"] for f in cert["factors"]]
    levels = {f["name"]: f["levels"] for f in cert["factors"]}
    forbidden = cert.get("forbidden", [])
    tests = [dict(zip(names, t)) for t in cert["tests"]]
    assert not any(holds(c, t) for c in forbidden for t in tests)
    possible = [x for x in (dict(zip(names, v)) for v in itertools.product(*levels.values()))
                if not any(holds(c, x) for c in forbidden)]
    known = list(forbidden)
    for s in cert.get("impossible", []):
        c = s["combination"]
        for a in levels[s["because"]]:
            assert any(all(c.get(n, a if n == s["because"] else None) == v for n, v in d.items())
                       for d in known), s
        assert not any(holds(c, x) for x in possible)
        known.append(c)
    missing = []
    for S in itertools.combinations(names, cert["strength"]):
        have = {tuple(t[n] for n in S) for t in tests}
        for v in {tuple(x[n] for n in S) for x in possible} - have:
            missing.append(dict(zip(S, v)))
        # what is left out and impossible is shown so
        for v in itertools.product(*(levels[n] for n in S)):
            c = dict(zip(S, v))
            if v not in have and c not in missing:
                assert any(all(c.get(n) == w for n, w in d.items()) for d in known), c
    return missing


def random_case(rng):
    k = rng.randint(2, 5)
    factors = {f"f{i}": [f"v{a}" for a in range(rng.randint(1, 4))] for i in range(k)}
    forbidden = []
    for _ in range(rng.randint(0, 6)):
        S = rng.sample(list(factors), min(k, rng.choice([1, 2, 2, 2, 3])))
        forbidden.append({n: rng.choice(factors[n]) for n in S})
    return factors, forbidden, rng.randint(1, min(3, k))


class Covering(unittest.TestCase):
    def test_random_plans(self):
        rng = random.Random(2)
        done = steps = 0
        for _ in range(250):
            factors, forbidden, t = random_case(rng)
            try:
                plan = covering_plan(factors, t, forbidden)
            except ValueError as e:  # nothing is permitted
                self.assertIn("no permitted test", str(e))
                self.assertFalse([x for x in itertools.product(*factors.values()) if not any(
                    holds(c, dict(zip(factors, x))) for c in forbidden)])
                continue
            cert = covering_certificate(factors, plan, t, forbidden)
            self.assertEqual(replay(cert), [])
            self.assertLessEqual(cert["atLeast"]["tests"], len(plan))
            done += 1
            steps += len(cert.get("impossible", []))
        self.assertGreater(done, 150)
        self.assertGreater(steps, 50)

    def test_gaps(self):
        rng = random.Random(3)
        for _ in range(100):
            factors, forbidden, t = random_case(rng)
            try:
                plan = covering_plan(factors, t, forbidden)[:-1]
            except ValueError:
                continue
            cert = covering_certificate(factors, plan, t, forbidden, allow_gaps=True)
            missing = replay(cert)
            self.assertEqual(sorted(map(str, missing)),
                             sorted(map(str, cert.get("notCovered", []))))
            if missing:
                with self.assertRaises(CoveringGap) as e:
                    covering_certificate(factors, plan, t, forbidden)
                self.assertEqual(len(e.exception.missing), len(missing))

    def test_start_and_errors(self):
        factors = {"a": ["0", "1"], "b": ["0", "1"], "c": ["0", "1"]}
        plan = covering_plan(factors, 2, start=[["0", "0", "0"]])
        self.assertEqual(plan[0], ["0", "0", "0"])
        self.assertEqual(replay(covering_certificate(factors, plan)), [])
        with self.assertRaises(ValueError):
            covering_plan(factors, 4)
        with self.assertRaises(ValueError):
            covering_certificate(factors, [["0", "0", "0"]], 2, [{"a": "0"}])
        with self.assertRaises(ValueError):
            covering_plan({"a": ["0", "0"]}, 1)


if __name__ == "__main__":
    unittest.main()
