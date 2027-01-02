"""Smallest sets of linear limits that cannot all hold."""

import copy
import unittest

from englib_cert import check, minimal_conflict_certificate

# two readings of one length that disagree, and a third length that plays no part
ROWS = [("first", {"a": 1}, 995, 1005), ("second", {"a": 1}, 1010, 1020),
        ("other", {"b": 1}, 0, 10)]


def certificate(rows=ROWS, **more):
    return minimal_conflict_certificate(unknowns=["a", "b"], rows=rows, **more)


def result(cert):
    return check([cert])[0]


def changed(change):
    cert = copy.deepcopy(certificate())
    change(cert)
    return result(cert)


class MinimalConflict(unittest.TestCase):
    def test_the_two_readings_are_named(self):
        cert = certificate()
        self.assertEqual([r for r, _ in cert["conflicts"][0]["using"]], [0, 1])
        self.assertEqual(result(cert).verdict, "limits-in-conflict")

    def test_assumptions_are_dropped_first(self):
        self.assertEqual(certificate(assumptions=["first"])["repair"]["dropped"], ["first"])
        self.assertEqual(certificate(assumptions=["second"])["repair"]["dropped"], ["second"])

    def test_bad_news_must_be_expected(self):
        self.assertFalse(changed(lambda c: None).verdict.startswith("within"))

    def test_a_witness_must_be_given_and_right(self):
        self.assertIn("minimal", changed(lambda c: c["conflicts"][0]["without"].pop()).error)
        self.assertIn("minimal", changed(
            lambda c: c["conflicts"][0]["without"][0].update(point=[[0, "1"]])).error)

    def test_the_multipliers_must_contradict(self):
        self.assertIn("cannot all hold", changed(
            lambda c: c["conflicts"][0]["using"].pop()).error)
        self.assertIn("multiplier 0", changed(
            lambda c: c["conflicts"][0]["using"].append([2, "0"])).error)

    def test_the_repair_must_meet_what_it_keeps(self):
        self.assertIn("does not meet", changed(
            lambda c: c["repair"].update(dropped=["other"])).error)

    def test_no_conflict_is_no_certificate(self):
        with self.assertRaisesRegex(ValueError, "no conflict"):
            certificate([ROWS[0], ROWS[2]])


if __name__ == "__main__":
    unittest.main()
