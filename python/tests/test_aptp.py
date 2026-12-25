"""Tests of the APTP reader (``englib_cert.aptp``) and of the search that follows its splits. They
need no checker: ``python3 -m unittest python/tests/test_aptp.py`` from the repository, or
``pytest``.
"""

from __future__ import annotations

import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from englib_cert import neural_net  # noqa: E402
from englib_cert.aptp import aptp_regions, parse_aptp, vnnlib_proof_from_aptp  # noqa: E402
from englib_cert.vnnlib import VnnlibCounterexample, vnnlib_proof_certificate  # noqa: E402

#: Outputs |x + y| + |x − y| and 0, from four neurons: x + y, −x − y, x − y, y − x.
NET = [([[1, 1], [-1, -1], [1, -1], [-1, 1]], [0, 0, 0, 0]), ([[1, 1, 1, 1], [0] * 4], [0, 0])]
DECLS = "".join(f"(declare-const {v} Real)\n" for v in ("X_0", "X_1", "Y_0", "Y_1"))
BOX = "".join(f"(assert (>= X_{i} -1.0))\n(assert (<= X_{i} 1.0))\n" for i in range(2))
NEURONS = "(declare-pwl N_1 N_2 ReLU)\n(declare-pwl N_3 ReLU)\n(declare-pwl N_4 ReLU)\n"
#: The first output never exceeds 2.
PROPERTY = DECLS + BOX + "(assert (>= Y_0 2.1))\n"
LEAVES = ("(assert (or (and (< N_1 0)(< N_3 0)) (and (< N_1 0)(>= N_3 0))"
          " (and (>= N_1 0) (< N_4 0))\n (and (>= N_1 0) (>= N_4 0))))")


def proof(leaves=LEAVES, out="(assert (>= Y_0 2.1))", box=BOX):
    return "; a comment\n" + DECLS + NEURONS + box + out + "\n" + leaves


def splits(cert):
    return [n for p in cert["proofs"] for n in p if "split" in n]


class Reader(unittest.TestCase):
    def test_parts(self):
        p = parse_aptp(proof())
        self.assertEqual(p.inputs, ((F(-1), F(1)),) * 2)
        self.assertEqual([(a.y_coef, a.bound) for a in p.outputs], [((F(-1), F(0)), F(-21, 10))])
        self.assertEqual(p.leaves[2], {("N", 1): (F(0), None), ("N", 4): (None, F(0))})
        self.assertEqual(aptp_regions(p, NET)[2], {(1, 0): (F(0), None), (1, 3): (None, F(0))})

    def test_input_splitting(self):
        p = parse_aptp(DECLS + "(assert (>= Y_0 2.1))(assert (or"
                       "(and (>= X_0 -1)(<= X_0 0.5)) (and (<= 0.5 X_0)(<= X_0 1))))")
        self.assertEqual(p.leaves, ({("X", 0): (F(-1), F(1, 2))}, {("X", 0): (F(1, 2), F(1))}))

    def test_neurons_of_later_layers(self):
        net = [([[1]] * 3, [0] * 3), ([[1] * 3] * 2, [0] * 2), ([[1, 1]], [0])]
        p = parse_aptp("(declare-pwl N_5 relu)(assert (or (and (< N_5 0)) (and (>= N_5 0))))")
        self.assertEqual(aptp_regions(p, net), [{(3, 1): (None, F(0))}, {(3, 1): (F(0), None)}])
        with self.assertRaisesRegex(ValueError, "5 hidden"):
            aptp_regions(parse_aptp("(declare-pwl N_6 ReLU)(assert (< N_6 0))"), net)

    def test_refused(self):
        for text, why in [("(declare-pwl N_1 Sigmoid)", "ReLU"), ("(declare-pwl N_0 ReLU)", "from 1"),
                          (DECLS + NEURONS + "(assert (or (and (< N_1 0.5))))", "0 only"),
                          (DECLS + NEURONS + "(assert (or (and (< N_9 0))))", "expected"),
                          (NEURONS + LEAVES + LEAVES, "second"), ("(check-sat x)", "expected")]:
            with self.assertRaisesRegex(ValueError, why):
                parse_aptp(text)


class Search(unittest.TestCase):
    def test_follows_the_splits(self):
        cert = vnnlib_proof_from_aptp(PROPERTY, NET, [proof()], search="lp")
        self.assertEqual(cert["property"], PROPERTY)
        self.assertEqual(splits(cert)[0], {"split": [0, 0]})

    def test_a_missing_leaf_is_searched(self):
        cert = vnnlib_proof_from_aptp(PROPERTY, NET, [proof("(assert (or (and (< N_4 0))))")],
                                      search="lp")
        self.assertEqual(splits(cert)[0], {"split": [0, 3]})
        leaves = sum("leaf" in n for n in cert["proofs"][0])
        self.assertEqual(leaves, len(splits(cert)) + 1)

    def test_boxes(self):
        text = ("(assert (or (and (>= X_0 -1)(<= X_0 0.25)(<= X_1 1))"
                "(and (>= X_0 0.25)(<= X_1 0.5)) (and (>= X_0 0.25)(>= X_1 0.5))))")
        cert = vnnlib_proof_from_aptp(PROPERTY, NET, [proof(text)], search="lp")
        self.assertEqual(splits(cert)[0], {"split": [0, 0], "var": "x", "value": 0.25})

    def test_a_false_property_is_refuted(self):
        with self.assertRaises(VnnlibCounterexample):
            vnnlib_proof_from_aptp(PROPERTY.replace("2.1", "1.5"), NET,
                                   [proof(out="(assert (>= Y_0 1.5))")])

    def test_another_property_is_refused(self):
        with self.assertRaisesRegex(ValueError, "no disjunct"):
            vnnlib_proof_from_aptp(PROPERTY, NET, [proof(out="(assert (<= Y_0 2.1))")])

    def test_single_precision_numbers_match(self):
        vnnlib_proof_from_aptp(PROPERTY, NET, [proof(out="(assert (>= Y_0 2.0999999046325684))")])

    def test_each_disjunct_gets_its_file(self):
        text = DECLS + BOX + "(assert (or (and (>= Y_0 2.1)) (and (>= Y_1 Y_0) (>= Y_1 1))))"
        cert = vnnlib_proof_from_aptp(text, NET, [proof()])
        self.assertEqual(len(cert["proofs"]), 2)
        self.assertEqual(cert["proofs"][0][0], {"split": [0, 0]})

    def test_regions_are_checked(self):
        for key, ends in [((1, 9), (None, 0)), ((3, 0), (None, 0)), ((1, 0), (None, 1))]:
            with self.assertRaisesRegex(ValueError, "regions"):
                neural_net.relu_proof_certificate(
                    layers=NET, input_low=[-1, -1], input_high=[1, 1], objective=[1, 0],
                    bound=3, regions=[{key: ends}])


class EmptyRegions(unittest.TestCase):
    """The Farkas vector of a region without any point, from HiGHS and from the simplex."""

    def test_both_solvers(self):
        S = neural_net._ReluSearch(neural_net._layers(NET), [F(-1)] * 2, [F(1)] * 2,
                                   [([F(1), F(0)], F(-5))])
        # x + y ≥ 0 and −x − y ≥ 0.5 have no common point; the claim, false elsewhere, holds there.
        B = S.narrow(S.narrow(S.B0, (1, 0), (F(0), F(2))), (1, 1), (F(1, 2), F(2)))
        found = [S._lp_python(B, S.target()[0], S.facts(B))]
        try:
            import scipy  # noqa: F401
            found.append(neural_net._highs(S, B, S.target()[0], S.facts(B)))
        except ImportError:
            pass
        for status, facts, cands, _ in found:
            self.assertEqual(status, "infeasible")
            self.assertTrue(any(S.low(B, S.target(), facts, S._exact(facts, c)) >= 0
                                for c in cands))


if __name__ == "__main__":
    unittest.main()
