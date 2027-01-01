"""Proofs of mixed-integer programs."""

import json
import unittest
from pathlib import Path

from englib_cert import check, vipr_certificate

CERTIFICATES = Path(__file__).resolve().parents[2] / "examples" / "certificates"


def proof(name):
    return json.loads((CERTIFICATES / f"{name}.json").read_text())["proof"]


def result(text):
    return check([vipr_certificate(text)])[0]


class Vipr(unittest.TestCase):
    def test_branching_shows_infeasibility(self):
        answer = result(proof("valid_vipr_branch_infeasible"))
        self.assertEqual(answer.verdict, "infeasible")

    def test_rounding_shows_the_optimum(self):
        answer = result(proof("valid_vipr_rounding_optimum"))
        self.assertEqual(answer.verdict, "optimum-bounded")

    def test_tampered_proofs_are_refused(self):
        good = proof("valid_vipr_branch_infeasible")
        for old, new in (("INT 1\n0", "INT 0"),                    # x need not be whole
                         ("{ uns 4 2 5 3 }", "{ uns 4 2 5 2 }"),    # not the two sides
                         ("{ lin 2 0 1 2 -2 }", "{ lin 2 0 1 2 2 }"),  # mixed directions
                         ("none G 1 0", "up2 G 1 1 0 1"),
                         ("DER 5", "DER 4")):
            with self.subTest(new=new):
                self.assertIn(old, good)
                self.assertFalse(result(good.replace(old, new)).ok)

    def test_a_false_solution_is_refused(self):
        good = proof("valid_vipr_rounding_optimum")
        answer = result(good.replace("corner 1 0 1", "corner 2 0 1 1 1"))
        self.assertIn("not feasible", answer.error)

    def test_incomplete_steps_are_refused(self):
        good = proof("valid_vipr_rounding_optimum")
        answer = result(good.replace("{ rnd 1 2 1/2 }", "{ lin incomplete 2 }"))
        self.assertIn("incomplete", answer.error)


if __name__ == "__main__":
    unittest.main()
