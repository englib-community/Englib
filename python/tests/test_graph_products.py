"""Tests of products, smooth functions and softmax rows in the ``net-graph`` producers (needs
numpy for the proofs; no checker needed)."""

import math
import random
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (GraphCounterexample, graph_bounds, graph_eval,  # noqa: E402
                         graph_float_bounds, graph_float_eval, graph_slopes, matmul_nodes,
                         net_graph_deployed_certificate, net_graph_proof_certificate)

try:
    import numpy as np

    from englib_cert import _graph_backward, _graph_functions
except ImportError:
    np = None

FUNCTIONS = ("square", "exp", "reciprocal", "sin", "cos")
LIBRARY = {"exp": 2, "sin": 2, "cos": 2}
#: x (1 - x)
LOGISTIC = [{"op": "dense", "weights": [[-1]], "bias": [1]}, {"op": "mul", "inputs": [0, 1]}]


class Evaluation(unittest.TestCase):
    def test_matmul(self):
        a, b = [1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12]
        pick = [{"op": "sparse", "input": 0, "rows": [[[i, 1]] for i in js], "bias": [0] * 6}
                for js in (range(6), range(6, 12))]
        for flip, want in ((False, [58, 64, 139, 154]), (True, [50, 68, 122, 167])):
            nodes = pick + matmul_nodes(3, 1, 2, 2, 3, 2, transpose=flip)
            self.assertEqual(graph_eval(nodes, a + b), want)

    def test_bounds_hold(self):
        rng = random.Random(0)
        for op in FUNCTIONS:
            for _ in range(20):
                lo = F(rng.randint(-30, 20), 10)
                hi = lo + F(rng.randint(0, 30), 10)
                if op == "reciprocal" and lo <= 0 <= hi:
                    self.assertRaises(ValueError, graph_bounds, [{"op": op}], [lo], [hi])
                    continue
                nodes = [{"op": op}, {"op": "mul", "inputs": [0, 1]}]
                (a,), (b,) = graph_bounds(nodes, [lo], [hi])
                (c,), (d,) = graph_float_bounds(nodes, [lo], [hi], library=LIBRARY)
                self.assertTrue(c <= a <= b <= d)
                (sl,), (sh,) = graph_slopes(nodes, [lo], [hi])
                ys = []
                for k in range(8):
                    x = lo + (hi - lo) * F(k, 7)
                    ys.append((x, graph_eval(nodes, [x])[0]))
                    self.assertTrue(a - F(1, 10**9) <= ys[-1][1] <= b + F(1, 10**9))
                    y = graph_float_eval(nodes, [x], library=LIBRARY)[0]
                    self.assertTrue(c <= y <= d)
                for (x, y), (z, w) in zip(ys, ys[1:]):
                    self.assertTrue(sl[0] * (z - x) - F(1, 10**9) <= w - y)
                    self.assertTrue(w - y <= sh[0] * (z - x) + F(1, 10**9))

    def test_softmax_rows(self):
        x = [1, 2, 3, 3, 2, 1]
        y = graph_eval([{"op": "softmax", "row": 3}], x)
        self.assertEqual(y[:3], graph_eval([{"op": "softmax"}], x[:3]))
        self.assertEqual(y[:3], y[:2:-1])
        self.assertRaises(ValueError, graph_eval, [{"op": "softmax", "row": 4}], x)


@unittest.skipIf(np is None, "numpy is not installed")
class Proofs(unittest.TestCase):
    def test_logistic(self):
        box = dict(nodes=LOGISTIC, input_low=[0], input_high=[1], objective=[1])
        for make in (net_graph_proof_certificate, net_graph_deployed_certificate):
            self.assertIn("proof", make(**box, bound=F(26, 100)))
            with self.assertRaises(GraphCounterexample) as e:
                make(**box, bound=F(24, 100))
            self.assertGreater(graph_eval(LOGISTIC, e.exception.input)[0], F(24, 100))

    def test_lines(self):
        for kind, f in (("exp", math.exp), ("recip", lambda z: 1 / z), ("sin", math.sin),
                        ("cos", math.cos)):
            for lo, hi in ((0.5, 2.0), (-3.0, -1.0), (1.0, 1.0), (0.1, 5.0)):
                a, b, c, d = _graph_functions.lines(np, kind, np.array([lo]), np.array([hi]))
                for z in np.linspace(lo, hi, 9):
                    self.assertLessEqual(a[0] * z + b[0], f(z) + 1e-9)
                    self.assertLessEqual(f(z), c[0] * z + d[0] + 1e-9)

    def test_planes(self):
        rng = np.random.default_rng(0)
        lo = rng.uniform(-1, 1, 6)
        hi = lo + rng.uniform(0, 1, 6)
        ops = [("softmax", 0, 3)]
        low, up = _graph_backward.Graph(ops, lo, hi).ranges()
        a, b, c, d = _graph_functions.planes(np, 3, lo, hi, low[1], up[1])
        for _ in range(50):
            x = rng.uniform(lo, hi).reshape(2, 3)
            y = np.exp(x) / np.exp(x).sum(-1, keepdims=True)
            self.assertTrue((np.einsum("rij,rj->ri", a, x) + b <= y + 1e-9).all())
            self.assertTrue((np.einsum("rij,rj->ri", c, x) + d >= y - 1e-9).all())

    def test_search_bound_is_below_the_truth(self):
        """The backward bounds of the search are true bounds, whatever the parameters."""
        nodes = [("affine", 0, [[(0, F(1)), (1, F(-1))], [(1, F(2))], [(0, F(1))]],
                  [F(0), F(1), F(1, 2)]),
                 ("softmax", 1), ("mul", 1, 2), ("sin", 3), ("square", 4),
                 ("affine", 5, [[(0, F(1)), (1, F(-2)), (2, F(1))]], [F(0)])]
        S = _graph_backward.Graph(nodes, [-1, -1], [1, 1])
        low, up = S.ranges()
        low[0] = low[0][None]
        C, E, c = np.array([[1.0]]), np.zeros((1, 2)), np.zeros(1)
        best = S.ascend((C, E, c), low, up, {}, np.inf, False)[0][0]
        x = np.random.default_rng(1).uniform(-1, 1, (2000, 2))
        self.assertLessEqual(best, S.run(x)[-1].min() + 1e-9)


if __name__ == "__main__":
    unittest.main()
