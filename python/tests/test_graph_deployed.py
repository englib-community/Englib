"""Tests of the ``net-graph-deployed`` producer (needs numpy; no checker needed)."""

import random
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from englib_cert import (GraphCounterexample, graph_eval, graph_float_eval,  # noqa: E402
                         net_graph_deployed_certificate, net_graph_proof_certificate)
from englib_cert.neural_net import _expand  # noqa: E402
from englib_cert.neural_net_graph_float import (_accuracies, _graph_box_float,  # noqa: E402
                                                _library, _precisions)
from test_graph_proof import random_graph  # noqa: E402

try:
    import numpy as np

    from englib_cert import _graph_backward
except ImportError:
    np = None

SUM = [{"op": "dense", "weights": [[1, 1]], "bias": [0]}]
BOX = dict(input_low=[-1, -1], input_high=[1, 1])
#: The unit roundoff of binary16.
U16 = F(1, 2048)


@unittest.skipIf(np is None, "numpy is not installed")
class GraphDeployed(unittest.TestCase):
    def test_rounding_counts(self):
        """x1 + x2 is at most 2 in exact arithmetic: a claim of 2 leaves no room for rounding."""
        exact = dict(nodes=SUM, **BOX, objective=[1])
        net_graph_proof_certificate(**exact, bound=2 + U16)
        with self.assertRaises(ValueError):
            net_graph_deployed_certificate(**exact, bound=2 + U16, fmt="binary16")
        with self.assertRaisesRegex(ValueError, "rounding errors alone"):
            net_graph_deployed_certificate(**exact, bound=2, fmt="e5m2")
        c = net_graph_deployed_certificate(**exact, bound=2 + 8 * U16, fmt="binary16")
        self.assertEqual((c["kind"], c["format"]), ("net-graph-deployed", "binary16"))
        self.assertNotIn("products", c)

    def test_counterexample(self):
        with self.assertRaises(GraphCounterexample):
            net_graph_deployed_certificate(nodes=SUM, **BOX, objective=[1], bound=1)

    def test_fields(self):
        c = net_graph_deployed_certificate(
            nodes=SUM + [{"op": "tanh"}], **BOX, objective=[1], bound=F(99, 100), products="exact",
            output="bfloat16", subnormals="flush", library={"tanh": 4})
        self.assertEqual([c[k] for k in ("format", "products", "output", "subnormals", "library")],
                         ["binary32", "exact", "bfloat16", "flush", {"tanh": 4}])
        with self.assertRaises(ValueError):         # no accuracy declared for the tanh
            net_graph_deployed_certificate(nodes=SUM + [{"op": "tanh"}], **BOX, objective=[1],
                                           bound=2)

    def test_overflow(self):
        with self.assertRaisesRegex(ValueError, "overflow"):
            net_graph_deployed_certificate(
                nodes=[{"op": "dense", "weights": [[60000, 60000]], "bias": [0]}], **BOX,
                objective=[1], bound=10 ** 6, fmt="binary16")

    def test_bounds_hold(self):
        """The ranges, the errors and the backward bounds hold for runs in binary16."""
        gen = np.random.default_rng(3)
        lib = {"tanh": 4}
        for seed in range(8):
            nodes = random_graph(random.Random(seed), smooth=seed % 4 == 0)
            ops, lo, hi = _expand(nodes, 16), [F(0)] * 16, [F(1)] * 16
            prec = _precisions("binary16", None, None, "keep")
            boxes = _graph_box_float(ops, lo, hi, prec, _library(lib), whole=True)
            S = _graph_backward.Graph(ops, lo, hi, (prec, boxes, _accuracies(_library(lib))))
            low, up = S.ranges()
            C = gen.normal(size=(6, 2))
            bound = S.back(S.top, C, 0.0, 0.0, low, up,
                           lambda i, A, a, l, u: A * gen.uniform(-1, 2, A.shape))[0]
            for _ in range(5):
                x = [F(int(v), 1024) for v in gen.integers(0, 1025, 16)]
                y = np.array([float(v) for v in graph_float_eval(nodes, x, "binary16",
                                                                 library=lib)])
                self.assertFalse(np.allclose(y, [float(v) for v in graph_eval(nodes, x)],
                                             rtol=0, atol=1e-9))
                self.assertTrue((y >= low[-1]).all() and (y <= up[-1]).all())
                self.assertTrue((C @ y >= bound).all())


if __name__ == "__main__":
    unittest.main()
