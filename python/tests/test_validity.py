"""The range of validity of measured numbers (needs the checker, as the other tests)."""

import json
import unittest
from pathlib import Path

from englib_cert import (aeration_certificate, braking_certificate, check, read_fraction,
                         with_validity)

ROOT = Path(__file__).resolve().parents[2]
TESTS = [{"speed": 8, "slowing": 4, "reaction": 1}, {"speed": 25, "slowing": 6, "reaction": 2}]


def car(**kw) -> dict:
    args = dict(speed=14, reaction="3/2", slowing=5, distance=45)
    args.update(kw)
    return braking_certificate(**args)


class Range(unittest.TestCase):
    def test_inside(self):
        r = check([with_validity(car(), TESTS)])[0]
        self.assertTrue(r.ok, r.error)
        self.assertEqual(r.validity, "in-range")

    def test_without_a_block(self):
        r = check([car()])[0]
        self.assertTrue(r.ok, r.error)
        self.assertEqual(r.validity, "none")

    def test_outside_is_refused_with_the_span(self):
        r = check([with_validity(car(speed=28, distance=150), TESTS)])[0]
        self.assertFalse(r.ok)
        self.assertIn("speed = 28 is above every test (the tests go from 8 to 25)", r.error)

    def test_below_is_refused(self):
        r = check([with_validity(car(slowing=3, distance=90), TESTS)])[0]
        self.assertFalse(r.ok)
        self.assertIn("slowing = 3 is below every test", r.error)

    def test_a_field_may_not_be_left_out(self):
        r = check([with_validity(car(), TESTS, fields=["speed", "slowing"])])[0]
        self.assertFalse(r.ok)
        self.assertIn("must include reaction", r.error)

    def test_a_test_may_not_record_more_than_the_fields(self):
        extra = [dict(t, temperature=10) for t in TESTS]
        r = check([with_validity(car(), extra, fields=["speed", "slowing", "reaction"])])[0]
        self.assertFalse(r.ok)

    def test_no_tests(self):
        r = check([with_validity(car(), [])])[0]
        self.assertFalse(r.ok)

    def test_another_kind(self):
        cert = aeration_certificate(kla=100, saturation="15/2", uptake=400, minimum=2)
        tests = [{"kla": 80, "saturation": 7, "uptake": 300},
                 {"kla": 150, "saturation": 8, "uptake": 500}]
        self.assertTrue(check([with_validity(cert, tests)])[0].ok)
        wide = aeration_certificate(kla=100, saturation="15/2", uptake=520, minimum=1)
        self.assertFalse(check([with_validity(wide, tests)])[0].ok)

    def test_a_kind_with_no_measured_numbers_refuses_the_block(self):
        cert = json.loads((ROOT / "examples/certificates/valid_triangle.json").read_text())
        r = check([with_validity(cert, TESTS)])[0]
        self.assertFalse(r.ok)


class EveryRangedKind(unittest.TestCase):
    """For each kind with a range, its valid examples pass with tests around their values and are
    refused with tests that all lie above them (so the fields of the table are the real ones)."""

    def cases(self):
        kinds = json.loads((ROOT / "docs/validation.json").read_text())["kinds"]
        ranged = {k: v["range"] for k, v in kinds.items() if v.get("range")}
        for f in sorted((ROOT / "examples/certificates").glob("valid_*.json")):
            cert = json.loads(f.read_text())
            fields = ranged.get(cert.get("kind"))
            if fields and "sha256" not in f.read_text():
                yield f.name, cert, fields

    def test_around_and_above(self):
        names, good, bad = [], [], []
        for name, cert, fields in self.cases():
            if not all(f in cert for f in fields):
                continue
            v = {f: read_fraction(cert[f]) for f in fields}
            around = [{f: x / 2 - 1 for f, x in v.items()}, {f: 2 * x + 1 for f, x in v.items()}]
            above = [{f: x + 1 for f, x in v.items()}, {f: x + 2 for f, x in v.items()}]
            names.append(name)
            good.append(with_validity(cert, around))
            bad.append(with_validity(cert, above))
        self.assertGreater(len(names), 20)
        for name, g, b in zip(names, check(good), check(bad)):
            self.assertTrue(g.ok, f"{name}: {g.error}")
            self.assertFalse(b.ok, name)
            self.assertIn("outside the range", b.error, name)


if __name__ == "__main__":
    unittest.main()
