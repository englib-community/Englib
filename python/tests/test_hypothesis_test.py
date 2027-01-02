"""Suppositions about an object, tested against measures."""

import copy
import unittest

from englib_cert import check, hypothesis_test_certificate

LENGTHS = [("a", {"a": 1}, 995, 1005), ("b", {"b": 1}, 1015, 1025)]


def certificate(supposed, measures=LENGTHS, unknowns=("a", "b")):
    rows = measures + [("supposed",) + supposed]
    return hypothesis_test_certificate(unknowns=list(unknowns), rows=rows,
                                       hypotheses=["supposed"])


EQUAL = ({"b": 1, "a": -1}, -2, 2)


def result(cert):
    return check([cert])[0]


def changed(change, supposed=EQUAL):
    cert = copy.deepcopy(certificate(supposed))
    change(cert["tests"][0])
    return result(cert)


class HypothesisTest(unittest.TestCase):
    def test_rejected_with_the_detectable_departure(self):
        cert = certificate(EQUAL)
        self.assertEqual([(r, str(y)) for r, y in cert["tests"][0]["detect"]], [(0, "-1"), (1, "1")])
        self.assertEqual(result(cert).verdict, "hypothesis-rejected")

    def test_rejected_from_below(self):
        self.assertEqual(result(certificate(({"b": 1, "a": -1}, 100, None))).verdict,
                         "hypothesis-rejected")

    def test_consistent(self):
        cert = certificate(({"b": 1, "a": -1}, 18, 22))
        self.assertIn("consistent", cert["tests"][0])
        self.assertEqual(result(cert).verdict, "hypotheses-consistent")

    def test_blind(self):
        cert = certificate(({"c": 1, "a": -1}, -2, 2), unknowns=("a", "b", "c"))
        self.assertIn("blind", cert["tests"][0])
        self.assertEqual(result(cert).verdict, "hypotheses-consistent")

    def test_claims_that_do_not_hold_are_refused(self):
        self.assertIn("rest on a hypothesis", changed(
            lambda t: t["rejected"].update(using=[[2, "1"]])).error)
        self.assertIn("beyond its tolerance", changed(
            lambda t: t["rejected"].update(using=[[0, "1"]])).error)
        self.assertIn("meet the measures", changed(
            lambda t: t["rejected"].update(point=[])).error)
        self.assertIn("detect", changed(lambda t: t.update(detect=[[0, "1"]])).error)
        self.assertIn("blind", changed(
            lambda t: (t.pop("detect"), t.update(blind=[[0, "1"]]))).error)
        self.assertIn("meet the hypothesis", changed(
            lambda t: t["consistent"].update(point=[[0, "1000"], [1, "1016"]]),
            ({"b": 1, "a": -1}, 18, 22)).error)

    def test_measures_that_contradict_each_other(self):
        with self.assertRaisesRegex(ValueError, "cannot all hold"):
            certificate(EQUAL, LENGTHS + [("again", {"a": 1}, 1100, 1110)])

    def test_a_long_chain(self):
        names = [f"p{i}" for i in range(41)]
        measures = [("origin", {"p0": 1}, 0, 0)]
        measures += [(f"m{i}", {f"p{i + 1}": 1, f"p{i}": -1}, 998, 1002) for i in range(40)]
        cert = hypothesis_test_certificate(
            unknowns=names, rows=measures + [("length", {"p40": 1}, 40200, 40300)],
            hypotheses=["length"])
        self.assertEqual(result(cert).verdict, "hypothesis-rejected")


if __name__ == "__main__":
    unittest.main()
