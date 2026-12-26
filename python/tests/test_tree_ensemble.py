"""Tests of the ``tree-ensemble-proof`` producer and of the readers of model files (pure Python, no
checker needed)."""

import itertools
import json
import random
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (TreeCounterexample, TreeEnsemble, read_lightgbm,  # noqa: E402
                         read_xgboost, tree_ensemble_bound, tree_ensemble_eval,
                         tree_ensemble_proof_certificate)

#: A model of one tree and two inputs in the JSON format of XGBoost, written by hand.
XGBOOST = {"learner": {
    "feature_names": [], "objective": {"name": "reg:squarederror"},
    "learner_model_param": {"base_score": "[5E-1]", "num_class": "0", "num_feature": "2",
                            "num_target": "1"},
    "gradient_booster": {"name": "gbtree", "model": {
        "iteration_indptr": [0, 1, 2], "tree_info": [0, 0], "trees": [
            {"left_children": [1, -1, 3, -1, -1], "right_children": [2, -1, 4, -1, -1],
             "split_indices": [0, 0, 1, 0, 0], "split_conditions": [0.1, -1, 2, 0.25, 0.5],
             "default_left": [1, 0, 0, 0, 0], "split_type": [0] * 5,
             "tree_param": {"size_leaf_vector": "1"}},
            {"left_children": [-1], "right_children": [-1], "split_indices": [0],
             "split_conditions": [0.125], "default_left": [0], "split_type": [0],
             "tree_param": {"size_leaf_vector": "1"}}]}}}, "version": [3, 5, 0]}

#: Two trees and two inputs in the text format of LightGBM, written by hand. ``decision_type`` 2: a
#: missing value is read as 0; 10: it goes left; 8: it goes right.
LIGHTGBM = """tree
version=v4
num_class=1
num_tree_per_iteration=1
max_feature_idx=1
feature_names=a b
average_output

Tree=0
num_leaves=3
num_cat=0
split_feature=0 1
threshold=1 -2.5
decision_type=10 2
left_child=-1 -2
right_child=1 -3
leaf_value=0.5 1.5 -1
is_linear=0
shrinkage=1


Tree=1
num_leaves=1
num_cat=0
leaf_value=3
is_linear=0
shrinkage=1


end of trees

pandas_categorical:null
"""


def random_model(rng):
    n, outs = rng.randint(1, 3), rng.randint(1, 2)
    cuts = [sorted(rng.sample([F(k, 2) for k in range(-6, 7)], 3)) for _ in range(n)]

    def tree(depth):
        if depth == 0 or rng.random() < 0.15:
            return F(rng.randint(-8, 8), rng.choice([1, 2, 3, 4]))
        j = rng.randrange(n)
        return j, rng.choice(cuts[j]), rng.random() < 0.5, tree(depth - 1), tree(depth - 1)
    m = TreeEnsemble(n, [(rng.randrange(outs), tree(3)) for _ in range(rng.randint(1, 5))],
                     [F(rng.randint(-3, 3), 2) for _ in range(outs)], rng.choice(["<", "<="]),
                     rng.choice([1, 3]))
    points = [sorted({c + d for c in cs for d in (-F(1, 4), 0, F(1, 4))}) for cs in cuts]
    return m, points


class TreeEnsembles(unittest.TestCase):
    def test_against_all_places(self):
        """The largest value, the claims and the trends agree with trying every place."""
        rng = random.Random(5)
        seen = {True: 0, False: 0}
        for _ in range(60):
            m, points = random_model(rng)
            low = [p[0] for p in points]
            high = [p[-1] for p in points]
            may = [0] if rng.random() < 0.3 else []
            sets = [p + ([None] if j in may else []) for j, p in enumerate(points)]
            y = {x: tree_ensemble_eval(m, x)[0] for x in itertools.product(*sets)}
            top = max(y.values())
            bound, value, x = tree_ensemble_bound(m, low, high, may_be_missing=may)
            self.assertEqual((bound, value, tree_ensemble_eval(m, x)[0]), (top, top, top))
            tree_ensemble_proof_certificate(m, low, high, may_be_missing=may,
                                            claims=[{"output": 0, "bound": top}])
            for claim in ({"output": 0, "bound": top, "strict": True},
                          {"output": 0, "bound": top - F(1, 1000)}):
                with self.assertRaises(TreeCounterexample) as e:
                    tree_ensemble_proof_certificate(m, low, high, claims=[claim],
                                                    may_be_missing=may)
                self.assertEqual(tree_ensemble_eval(m, e.exception.input)[0], top)
            for direction, s in (("up", 1), ("down", -1)):
                true = all(s * y[a] <= s * y[a[:-1] + (q,)] for a in y if a[-1] is not None
                           for q in points[-1] if q > a[-1])
                trend = {"input": m.n_inputs - 1, "direction": direction}
                seen[true] += 1
                if true:
                    tree_ensemble_proof_certificate(m, low, high, trends=[trend],
                                                    may_be_missing=may)
                    continue
                with self.assertRaises(TreeCounterexample) as e:
                    tree_ensemble_proof_certificate(m, low, high, trends=[trend],
                                                    may_be_missing=may)
                a, b = e.exception.input, e.exception.raised
                self.assertLess(a[-1], b[-1])
                self.assertEqual(a[:-1], b[:-1])
                self.assertGreater(s * tree_ensemble_eval(m, a)[0],
                                   s * tree_ensemble_eval(m, b)[0])
        self.assertGreater(min(seen.values()), 10)

    def test_wins(self):
        m = TreeEnsemble(1, [(0, (0, 1, False, 0, 2)), (1, (0, 2, False, 1, 0))], [0, 0])
        c = tree_ensemble_proof_certificate(m, [1], [5], claims=[{"wins": 0}])
        self.assertEqual(c["claims"][0]["above"], [0, 1])
        with self.assertRaises(TreeCounterexample) as e:
            tree_ensemble_proof_certificate(m, [0], [5], claims=[{"wins": 0}])
        self.assertLess(e.exception.input[0], 1)

    def test_rounding_needs_room(self):
        trees = [(0, F(1, 2 ** 20)) for _ in range(50)]
        m = TreeEnsemble(1, trees, [1], format="binary32")
        exact = tree_ensemble_eval(m, [0])[0]
        with self.assertRaisesRegex(ValueError, "too close"):
            tree_ensemble_proof_certificate(m, [0], [1], claims=[{"output": 0, "bound": exact}])
        bound, _, _ = tree_ensemble_bound(m, [0], [1])
        self.assertGreater(bound, exact)
        tree_ensemble_proof_certificate(m, [0], [1], claims=[{"output": 0, "bound": bound}])

    def test_box_rounded_outwards(self):
        m = TreeEnsemble(2, [(0, (0, F(1, 2), False, 0, 1))], [0], input_format="binary32")
        c = tree_ensemble_proof_certificate(m, [0.1, F(1, 10 ** 60)], [0.3, F(1, 3)],
                                            claims=[{"output": 0, "bound": 0}])
        lo, hi = [F(v) for v in c["inputLow"]], [F(v) for v in c["inputHigh"]]
        self.assertTrue(lo[0] < F(0.1) and lo[1] == 0)
        self.assertTrue(F(0.3) < hi[0] and F(1, 3) < hi[1])
        for q in lo + hi:
            self.assertLessEqual(abs(q.numerator).bit_length(), 24)

    def test_read_xgboost(self):
        for source in (XGBOOST, json.dumps(XGBOOST)):
            m = read_xgboost(source)
            tenth = F(13421773, 2 ** 27)  # 0.1 as binary32
            self.assertEqual(m.trees[0][1][1], tenth)
            self.assertEqual((m.comparison, m.format, m.input_format),
                             ("<", "binary32", "binary32"))
            f = F(5, 8)
            self.assertEqual([tree_ensemble_eval(m, x)[0] - f for x in (
                [0, 0], [tenth, 0], [tenth, 2], [None, 0], [1, None])],
                [-1, F(1, 4), F(1, 2), -1, F(1, 2)])
        self.assertEqual(len(read_xgboost(XGBOOST, rounds=1).trees), 1)
        bad = json.loads(json.dumps(XGBOOST))
        bad["learner"]["gradient_booster"]["model"]["trees"][0]["split_type"][0] = 1
        with self.assertRaisesRegex(ValueError, "categorical"):
            read_xgboost(bad)
        bad = json.loads(json.dumps(XGBOOST))
        bad["learner"]["gradient_booster"]["model"]["weight_drop"] = [0.5, 1]
        with self.assertRaisesRegex(ValueError, "weights"):
            read_xgboost(bad)
        bad = json.loads(json.dumps(XGBOOST))
        bad["learner"]["objective"]["name"] = "my:objective"
        with self.assertRaisesRegex(ValueError, "base_margin"):
            read_xgboost(bad)
        self.assertEqual(read_xgboost(bad, base_margin=2).base, [2])
        bad["learner"]["objective"]["name"] = "binary:logistic"
        self.assertEqual(read_xgboost(bad).base, [0])
        bad["learner"]["learner_model_param"]["base_score"] = "2E-1"
        m = read_xgboost(bad)
        self.assertAlmostEqual(float(m.base[0]), -1.3862943611, places=7)
        self.assertGreater(m.base_error[0], 0)

    def test_read_lightgbm(self):
        m = read_lightgbm(LIGHTGBM)
        self.assertEqual((m.n_inputs, m.divisor, m.comparison), (2, 2, "<="))
        self.assertEqual([2 * tree_ensemble_eval(m, x)[0] - 3 for x in (
            [1, 0], [2, F(-5, 2)], [2, 0], [None, 0], [2, None])],
            [F(1, 2), F(3, 2), -1, F(1, 2), -1])
        # an infinite threshold only separates missing values
        t = read_lightgbm(LIGHTGBM.replace("threshold=1 ", "threshold=inf ")
                          .replace("decision_type=10", "decision_type=8"))
        self.assertEqual([2 * tree_ensemble_eval(t, x)[0] - 3 for x in (
            [1e300, 0], [-1e300, 0], [None, 0])], [F(1, 2), F(1, 2), -1])
        for old, new, message in (("num_cat=0", "num_cat=1", "categorical"),
                                  ("is_linear=0", "is_linear=1", "linear"),
                                  ("decision_type=10 2", "decision_type=4 2", "zero"),
                                  ("version=v4", "version=v2", "version")):
            with self.assertRaisesRegex(ValueError, message):
                read_lightgbm(LIGHTGBM.replace(old, new, 1))


if __name__ == "__main__":
    unittest.main()
