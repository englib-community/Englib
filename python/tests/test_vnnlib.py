"""Tests of the VNN-LIB reader (``englib_cert.vnnlib``): the parser, its cases and the
certificates. They need no checker: ``python3 -m unittest
python/tests/test_vnnlib.py`` from the repository, or ``pytest``.
"""

from __future__ import annotations

import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from englib_cert.vnnlib import (VnnlibAtom, VnnlibCounterexample, dense_layers,  # noqa: E402
                                parse_vnnlib, vnnlib_cases, vnnlib_proof_certificate,
                                vnnlib_unsafe)


def decls(n, m):
    return "".join(f"(declare-const X_{i} Real)\n" for i in range(n)) + "".join(
        f"(declare-const Y_{j} Real)\n" for j in range(m))


def box(lo, hi):
    return "".join(f"(assert (>= X_{i} {l}))\n(assert (<= X_{i} {u}))\n"
                   for i, (l, u) in enumerate(zip(lo, hi)))


#: One input; outputs max(0, x) and max(0, -x).
ABS = [([[1], [-1]], [0, 0]), ([[1, 0], [0, 1]], [0, 0])]


class Parser(unittest.TestCase):
    def test_box(self):
        p = parse_vnnlib(decls(2, 1) + box(["-1.0", "0"], ["1.0", "2.5e-1"])
                         + "(assert (<= Y_0 0.5))")
        self.assertEqual((p.n_inputs, p.n_outputs, len(p.disjuncts)), (2, 1, 1))
        (case,) = vnnlib_cases(p)
        self.assertEqual(case.input_low, (F(-1), F(0)))
        self.assertEqual(case.input_high, (F(1), F(1, 4)))
        self.assertEqual([(x.y_coef, x.bound, x.strict) for x in case.atoms],
                         [((F(1),), F(1, 2), False)])
        self.assertFalse(case.empty)

    def test_numbers_are_exact_decimals(self):
        p = parse_vnnlib(decls(1, 1) + "(assert (<= X_0 0.1))(assert (>= X_0 -1.5E+1))"
                         "(assert (<= Y_0 2e-3))(assert (>= Y_0 (- .5)))")
        (case,) = vnnlib_cases(p)
        self.assertEqual((case.input_low, case.input_high), ((F(-15),), (F(1, 10),)))
        self.assertEqual([a.bound for a in case.atoms], [F(1, 500), F(1, 2)])

    def test_comments_and_skipped_commands(self):
        p = parse_vnnlib("; a comment (with a parenthesis\n(set-logic QF_LRA)\n"
                         + decls(1, 1) + "(assert (<= X_0 1)) ; trailing ) comment\n"
                         '(set-info :source "a (string")\n(check-sat)\n(exit)')
        self.assertEqual(p.disjuncts, ((VnnlibAtom((F(1),), (F(0),), F(1)),),))

    def test_disjunction_of_conjunctions(self):
        p = parse_vnnlib(decls(1, 2) + box([0], [1])
                         + "(assert (or (and (>= Y_1 Y_0)) (and (<= Y_0 0.5) (>= Y_1 0))))")
        self.assertEqual(len(p.disjuncts), 2)
        a, b = vnnlib_cases(p)
        self.assertEqual([(x.y_coef, x.bound, x.strict) for x in a.atoms],
                         [((F(1), F(-1)), F(0), False)])
        self.assertEqual([(x.y_coef, x.bound, x.strict) for x in b.atoms],
                         [((F(1), F(0)), F(1, 2), False),
                          ((F(0), F(-1)), F(0), False)])
        self.assertEqual(a.input_low, b.input_low)

    def test_boxes_inside_the_disjunction(self):
        p = parse_vnnlib(decls(1, 1) + "(assert (or (and (>= X_0 0) (<= X_0 1) (<= Y_0 0))"
                         " (and (>= X_0 2) (<= X_0 3) (>= Y_0 1))))")
        a, b = vnnlib_cases(p)
        self.assertEqual((a.input_low, a.input_high), ((F(0),), (F(1),)))
        self.assertEqual((b.input_low, b.input_high), ((F(2),), (F(3),)))

    def test_and_of_ors_is_distributed(self):
        p = parse_vnnlib(decls(1, 2) + "(assert (or (<= Y_0 0) (<= Y_1 0)))"
                         "(assert (or (>= Y_0 1) (>= Y_1 1) (>= Y_0 Y_1)))")
        self.assertEqual(len(p.disjuncts), 6)
        with self.assertRaisesRegex(ValueError, "more than 4 disjuncts"):
            parse_vnnlib(decls(1, 2) + "(assert (or (<= Y_0 0) (<= Y_1 0)))"
                         "(assert (or (>= Y_0 1) (>= Y_1 1) (>= Y_0 Y_1)))", max_disjuncts=4)

    def test_linear_terms(self):
        p = parse_vnnlib(decls(2, 2) + "(assert (<= (+ (* 2 X_0) (- X_1) 1) (/ Y_0 4)))"
                         "(assert (< (- Y_0 Y_1 0.5) 0))(assert (= X_0 0.25))")
        mixed, strict, le, ge = p.disjuncts[0]
        self.assertEqual(mixed, VnnlibAtom((F(2), F(-1)), (F(-1, 4), F(0)), F(-1)))
        self.assertEqual(strict, VnnlibAtom((F(0), F(0)), (F(1), F(-1)), F(1, 2), True))
        self.assertEqual((le.bound, ge.bound, ge.x_coef), (F(1, 4), F(-1, 4), (F(-1), F(0))))

    def test_chained_and_constant_comparisons(self):
        p = parse_vnnlib(decls(1, 1) + "(assert (<= 0 X_0 1))(assert (<= 1 2))"
                         "(assert (or false (>= Y_0 0)))(assert true)")
        self.assertEqual(len(p.disjuncts), 1)
        self.assertEqual(len(p.disjuncts[0]), 3)
        self.assertEqual(parse_vnnlib(decls(1, 1) + "(assert (<= 2 1))").disjuncts, ())

    def test_errors(self):
        d = decls(2, 1)
        for text, why in [
                (d + "(assert (<= (* X_0 X_1) 1))", "product of variables"),
                (d + "(assert (<= (/ 1 X_0) 1))", "division by a variable"),
                (d + "(assert (<= (exp X_0) 1))", "operator exp is not taken"),
                (d + "(assert (not (<= X_0 1)))", "not is not taken"),
                (d + "(assert (=> (<= X_0 1) (<= Y_0 1)))", "=> is not taken"),
                (d + "(assert (<= X_2 1))", "declared variable"),
                (d + "(assert (<= X_0 1e))", "declared variable"),
                (d + "(assert (<= X_0))", "two terms"),
                (d + "(assert (<= X_0 1)", "never closed"),
                (d + "(assert (<= X_0 1)))", "without"),
                (d + "(declare-const X_0 Real)", "declared twice"),
                ("(declare-const X_0 Int)", "only the type Real"),
                ("(declare-const Z_0 Real)", "named X_i"),
                ("(declare-const X_1 Real)", "numbered from 0"),
                (d + "(define-fun f () Real 1)", "command define-fun is not taken"),
                ("(declare-network N (declare-input X float32 [2]))", "version 2"),
                (d + "(assert (<= X_0 (/ 1 0)))", "division by zero")]:
            with self.assertRaisesRegex(ValueError, why, msg=text):
                parse_vnnlib(text)

    def test_error_gives_the_line(self):
        with self.assertRaisesRegex(ValueError, "line 4"):
            parse_vnnlib("; c\n" + decls(1, 1) + "(assert (not (<= X_0 1)))")


class Cases(unittest.TestCase):
    def test_mixed_atom_is_kept(self):
        p = parse_vnnlib(decls(1, 1) + box([0], [1]) + "(assert (<= Y_0 X_0))")
        c, = vnnlib_cases(p)
        self.assertEqual([(a.x_coef, a.y_coef, a.bound) for a in c.atoms],
                         [((F(-1),), (F(1),), F(0))])

    def test_missing_bound_is_refused(self):
        p = parse_vnnlib(decls(2, 1) + box([0], [1]) + "(assert (<= X_1 1))")
        with self.assertRaisesRegex(ValueError, "X_1 has no lower bound"):
            vnnlib_cases(p)

    def test_input_constraint_and_empty_box(self):
        p = parse_vnnlib(decls(2, 1) + box([0, 0], [1, 1]) + "(assert (<= (+ X_0 X_1) 1))"
                         "(assert (or (<= Y_0 0) (>= X_0 2)))")
        a, b = vnnlib_cases(p)
        self.assertEqual(a.input_constraints, (((F(1), F(1)), F(1)),))
        self.assertTrue(b.empty and not a.empty)

    def test_dense_layers(self):
        nodes = [{"op": "dense", "input": 0, "weights": [[1], [-1]], "bias": [0, 0]},
                 {"op": "relu", "input": 1},
                 {"op": "dense", "input": 2, "weights": [[1, 0], [0, 1]], "bias": [0, 0]}]
        self.assertEqual(dense_layers(nodes), [(W, b) for W, b in ABS])
        with self.assertRaisesRegex(ValueError, "end with a dense layer"):
            dense_layers(nodes[:2])
        with self.assertRaisesRegex(ValueError, "sigmoid where relu"):
            dense_layers([nodes[0], {"op": "sigmoid", "input": 1}, nodes[2]])
        with self.assertRaisesRegex(ValueError, "not a chain"):
            dense_layers([nodes[0], nodes[1], dict(nodes[2], input=0)])


class Proofs(unittest.TestCase):
    """The certificates written; `Tests/VnnlibProof.lean` checks proofs in Lean."""

    def leaves(self, text, layers=ABS):
        c = vnnlib_proof_certificate(text, layers)
        self.assertEqual((c["kind"], c["property"]), ("vnnlib-proof", text))
        return [sum("leaf" in k for k in p) for p in c["proofs"]]

    def test_one_atom(self):
        self.assertEqual(len(self.leaves(
            decls(1, 2) + box([-1], [1]) + "(assert (<= (+ Y_0 Y_1) -0.5))")), 1)

    def test_strict_atom_on_the_edge(self):
        self.leaves(decls(1, 2) + box([-1], [1]) + "(assert (< (+ Y_0 Y_1) 0))")
        with self.assertRaises(VnnlibCounterexample) as e:
            self.leaves(decls(1, 2) + box([-1], [1]) + "(assert (<= (+ Y_0 Y_1) 0))")
        self.assertEqual(e.exception.input, [F(0)])

    def test_different_inputs_break_different_atoms(self):
        self.leaves(decls(1, 2) + box([-1], [1]) + "(assert (and (>= Y_0 0.5) (>= Y_1 0.5)))")

    def test_atom_on_inputs_and_outputs(self):
        # |x| < x never holds; |x| <= x does, for x >= 0
        text = decls(1, 2) + box([-1], [1]) + "(assert (< (+ Y_0 Y_1) X_0))"
        self.leaves(text)
        with self.assertRaises(VnnlibCounterexample):
            self.leaves(text.replace("(< ", "(<= "))

    def test_empty_input_sets(self):
        by_box = decls(1, 2) + box([1], [-1])
        self.assertEqual(vnnlib_proof_certificate(by_box, ABS)["proofs"], [[]])
        by_constraint = decls(2, 1) + box([0, 0], [1, 1]) + "(assert (>= (+ X_0 X_1) 3))"
        self.assertEqual(self.leaves(by_constraint, [([[1, 1]], [0])]), [1])

    def test_counterexample_from_the_search(self):
        text = decls(1, 2) + box([-1], [0.7]) + "(assert (<= (+ Y_0 Y_1) 0.05))"
        with self.assertRaises(VnnlibCounterexample) as e:
            vnnlib_proof_certificate(text, ABS)
        x = e.exception.input
        self.assertLessEqual(abs(x[0]), F(1, 20))
        self.assertEqual(vnnlib_unsafe(parse_vnnlib(text), ABS, x), 0)
        self.assertIsNone(vnnlib_unsafe(parse_vnnlib(text), ABS, [F(1, 2)]))

    def test_no_output_atom(self):
        with self.assertRaises(VnnlibCounterexample):
            vnnlib_proof_certificate(decls(1, 2) + box([-1], [1]), ABS)

    def test_sizes_must_agree(self):
        with self.assertRaisesRegex(ValueError, "2 inputs and 1 outputs"):
            vnnlib_proof_certificate(decls(2, 1) + box([0, 0], [1, 1]), ABS)


if __name__ == "__main__":
    unittest.main()
