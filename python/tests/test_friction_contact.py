"""Tests of the ``friction-contact`` producer: known answers, and the exact conditions that the
checker tests, computed here again (no checker needed)."""

import importlib.util
import random
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (Contact, force_closure_certificate,  # noqa: E402
                         friction_contact_certificate, friction_limits, read_fraction)

HAS_SCIPY = importlib.util.find_spec("scipy") is not None


def vec(v):
    v = [read_fraction(x) for x in v]
    return v + [F(0)] * (3 - len(v))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def turn(m, dim):
    return [F(0)] * 3 if m is None else vec(m) if dim == 3 else [F(0), F(0), read_fraction(m[0])]


def holds(cert):
    """The conditions of the checker for ``balance`` and ``no-balance``."""
    dim, n = cert["dim"], len(cert["bodies"])
    for case in cert["cases"]:
        total = [[F(0)] * 6 for _ in range(n)]
        for ld in case["loads"]:
            f = vec(ld["force"])
            m = [a + b for a, b in zip(cross(vec(ld["point"]), f), turn(ld.get("moment"), dim))]
            total[ld["body"]] = [a + b for a, b in zip(total[ld["body"]], f + m)]
        moves = [vec(r[:dim]) + turn(r[dim:], dim) for r in case.get("motion", [])]
        for j, c in enumerate(cert["contacts"]):
            normal, mu = vec(c["normal"]), read_fraction(c["friction"])
            for k, p in enumerate(map(vec, c["points"])):
                if moves:
                    v = [a + b for a, b in zip(moves[c["body"]][:3],
                                               cross(moves[c["body"]][3:], p))]
                    if "other" in c:
                        o = moves[c["other"]]
                        v = [x - a - b for x, a, b in zip(v, o[:3], cross(o[3:], p))]
                    a = dot(v, normal)
                    if a < 0 or mu**2 * dot(normal, normal) * dot(v, v) > (1 + mu**2) * a * a:
                        return False
                    continue
                f = vec(case["forces"][j][k])
                a = dot(f, normal)
                if a < 0 or dot(normal, normal) * dot(f, f) > (1 + mu**2) * a * a:
                    return False
                w = f + cross(p, f)
                total[c["body"]] = [x + y for x, y in zip(total[c["body"]], w)]
                if "other" in c:
                    total[c["other"]] = [x - y for x, y in zip(total[c["other"]], w)]
        if moves and sum(dot(t, m) for t, m in zip(total, moves)) <= 0:
            return False
        if not moves and any(x for t in total for x in t):
            return False
    return True


def slope(rise, mu, dim=2):
    """A block with a square base on a slope: it holds when ``rise <= mu``."""
    down = (rise, -1) if dim == 2 else (rise, 0, -1)
    base = [(-1, 0), (1, 0)] if dim == 2 else [(1, 1, 0), (-1, 1, 0), (-1, -1, 0), (1, -1, 0)]
    up = (0, 1) if dim == 2 else (0, 0, 1)
    return friction_contact_certificate(["block"], [Contact("slope", "block", up, mu, base)],
                                        {"weight": [("block", up, down)]})


@unittest.skipUnless(HAS_SCIPY, "needs SciPy")
class FrictionContact(unittest.TestCase):

    def test_slope_at_its_limit(self):
        for dim in (2, 3):
            with self.subTest(dim):
                at, beyond = slope(F(3, 10), F(3, 10), dim), slope(F(32, 100), F(3, 10), dim)
                self.assertEqual((at["claim"], beyond["claim"]), ("balance", "no-balance"))
                self.assertTrue(holds(at) and holds(beyond))

    def test_limits_of_a_common_friction_coefficient(self):
        low, high, a, b = friction_limits(lambda mu: slope(F(1, 4), mu), 0, 1, steps=10)
        self.assertTrue(low < F(1, 4) <= high)
        self.assertEqual((a["claim"], b["claim"]), ("no-balance", "balance"))

    def test_two_bodies_push_each_other(self):
        contacts = [Contact("floor", "low", (0, 1), F(1, 2), [(0, 0), (2, 0)]),
                    Contact("top", "high", (0, 1), F(1, 5), [(0, 1), (2, 1)], other="low")]
        weights = [("low", (1, F(1, 2)), (0, -10)), ("high", (1, F(3, 2)), (0, -10))]
        for push, claim in ((2, "balance"), (F(21, 10), "no-balance")):
            cert = friction_contact_certificate(["low", "high"], contacts, {
                "push": weights + [("high", (1, 1), (push, 0))]})
            self.assertEqual(cert["claim"], claim)
            self.assertTrue(holds(cert))

    def test_two_fingers_do_not_hold_a_couple_about_their_line(self):
        fingers = [Contact("a", "jar", (1, 0, 0), 1, [(-1, 0, 0)]),
                   Contact("b", "jar", (-1, 0, 0), 1, [(1, 0, 0)]),
                   Contact("c", "jar", (0, -1, 0), 1, [(0, 1, 0)])]
        two = force_closure_certificate(["jar"], fingers[:2], "jar")
        self.assertEqual((two["claim"], two["cases"][0]["name"]), ("no-balance", "+couple x"))
        self.assertTrue(holds(two))
        self.assertEqual(force_closure_certificate(["jar"], fingers, "jar")["claim"],
                         "force-closure")

    def test_random_problems(self):
        rng = random.Random(7)
        claims = set()
        for _ in range(40):
            dim = rng.choice([2, 3])

            def point():
                return [F(rng.randint(-8, 8), 4) for _ in range(dim)]
            contacts = [Contact(f"c{j}", "a", [rng.choice([-1, 1]), *point()[1:]],
                                F(rng.randint(0, 12), 10), [point(), point()],
                                other=rng.choice([None, "b"])) for j in range(4)]
            contacts.append(Contact("d", "b", [1] * dim, 1, [point()]))
            contacts.append(Contact("e", "b", [-1] * dim, 1, [point(), point()]))
            cert = friction_contact_certificate(["a", "b"], contacts,
                                                {"k": [("a", point(), point())]})
            claims.add(cert["claim"])
            self.assertTrue(holds(cert))
        self.assertEqual(claims, {"balance", "no-balance"})

    def test_claims_that_do_not_hold_are_refused(self):
        contact = [Contact("floor", "b", (0, 1), F(1, 10), [(0, 0)])]
        with self.assertRaisesRegex(ValueError, "no contact forces"):
            friction_contact_certificate(["b"], contact, {"k": [("b", (0, 0), (1, -1))]},
                                         claim="balance")
        with self.assertRaisesRegex(ValueError, "can balance"):
            friction_contact_certificate(["b"], contact, {"k": [("b", (0, 0), (0, -1))]},
                                         claim="no-balance")
        with self.assertRaisesRegex(ValueError, "there is no body"):
            friction_contact_certificate(["a"], contact, {"k": [("a", (0, 0), (0, -1))]})


if __name__ == "__main__":
    unittest.main()
