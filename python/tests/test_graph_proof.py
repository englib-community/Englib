"""Tests of the ``net-graph-proof`` producer (needs numpy; no checker needed)."""

import random
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (GraphCounterexample, graph_eval,  # noqa: E402
                         net_graph_proof_certificate)
from englib_cert.neural_net import _expand  # noqa: E402

try:
    import numpy as np

    from englib_cert import _graph_backward
except ImportError:
    np = None

TOY = [{"op": "dense", "weights": [[1, 1], [1, -1]], "bias": [0, 0]}, {"op": "relu"},
       {"op": "dense", "weights": [[1, 1]], "bias": [0]}]


def random_graph(rng, smooth=False):
    """A 1 x 4 x 4 image, a convolution, a residual block, a pooling and a dense layer."""
    def fr(k=2):
        return F(rng.randint(-64, 64), 64 * k)

    def conv(c, o):
        return {"op": "conv2d", "channels": c, "height": 4, "width": 4, "padding": [1, 1],
                "kernel": [[[[fr() for _ in range(3)] for _ in range(3)] for _ in range(c)]
                           for _ in range(o)], "bias": [fr(4) for _ in range(o)]}
    return [conv(1, 2), {"op": "tanh"} if smooth else {"op": "relu"}, conv(2, 2),
            {"op": "add", "inputs": [2, 3]},
            {"op": "leakyRelu", "slope": rng.choice([F(1, 8), F(-1), F(3, 2)])},
            {"op": "maxpool2d", "channels": 2, "height": 4, "width": 4, "size": [2, 2]},
            {"op": "dense", "weights": [[fr() for _ in range(8)] for _ in range(2)],
             "bias": [fr(), fr()]}]


@unittest.skipIf(np is None, "numpy is not installed")
class GraphProof(unittest.TestCase):
    def test_toy(self):
        box = dict(nodes=TOY, input_low=[-1, -1], input_high=[1, 1], objective=[1])
        c = net_graph_proof_certificate(**box, bound=F(201, 100))
        self.assertEqual(sum("split" in n for n in c["proof"]), 2)
        self.assertEqual(sum("backward" in n for n in c["proof"]), 3)
        with self.assertRaises(GraphCounterexample) as e:
            net_graph_proof_certificate(**box, bound=F(19, 10))
        self.assertGreater(graph_eval(TOY, e.exception.input)[0], F(19, 10))

    def test_residual_connection_cancels(self):
        nodes = [{"op": "dense", "weights": [[-1]], "bias": [0]}, {"op": "add", "inputs": [0, 1]}]
        c = net_graph_proof_certificate(nodes=nodes, input_low=[-1], input_high=[1],
                                        objective=[1], bound=F(1, 1000))
        self.assertEqual(c["proof"], [{"ranges": True}, {"backward": [{}]}])

    def test_pooling_is_split(self):
        """x1 + x2 - max(x1, x2) = min(x1, x2) is at most 1 on [0, 1] x [0, 2]."""
        nodes = [{"op": "maxpool", "groups": [[0, 1]]},
                 {"op": "dense", "weights": [[-1]], "bias": [0]},
                 {"op": "dense", "input": 0, "weights": [[1, 1]], "bias": [0]},
                 {"op": "add", "inputs": [2, 3]}]
        c = net_graph_proof_certificate(nodes=nodes, input_low=[0, 0], input_high=[1, 2],
                                        objective=[1], bound=F(101, 100))
        self.assertTrue(c["proof"])

    def test_tanh(self):
        """tanh(x) - x / 3 is at most 0.435 on [-3, 3]: seen by lines, on parts of the box."""
        nodes = [{"op": "tanh"}, {"op": "dense", "input": 0, "weights": [[F(-1, 3)]], "bias": [0]},
                 {"op": "add", "inputs": [1, 2]}]
        box = dict(nodes=nodes, input_low=[-3], input_high=[3], objective=[1])
        c = net_graph_proof_certificate(**box, bound=F(45, 100))
        self.assertIn([0, 0], [n.get("split") for n in c["proof"]])
        with self.assertRaises(GraphCounterexample):
            net_graph_proof_certificate(**box, bound=F(43, 100))

    def test_lines(self):
        """The lines hold on a grid, and a sigmoid lies in its box."""
        gen = np.random.default_rng(1)
        for kind in ("sigmoid", "tanh"):
            for _ in range(200):
                l, u = np.sort(gen.normal(size=2) * 4)
                a, b, c, d = _graph_backward._lines(kind, np.array([l]), np.array([u]))
                z = np.linspace(l, u, 50)
                y = _graph_backward._smooth(kind, z[None])[0]
                self.assertTrue((a * z + b <= y + 1e-12).all() and (y <= c * z + d + 1e-12).all())

    def test_claims(self):
        with self.assertRaises(ValueError):
            net_graph_proof_certificate(nodes=TOY, input_low=[-1, -1], input_high=[1, 1])
        c = net_graph_proof_certificate(
            nodes=TOY, input_low=[-1, -1], input_high=[1, 1],
            any_of=[{"objective": [1], "bound": F(3, 2)}, {"inputs": [-1, 0], "bound": F(-2, 5)}])
        self.assertEqual(len(c["anyOf"]), 2)

    def test_hints(self):
        """Splits and slopes of another verifier: followed, completed where they are not enough,
        and refused when they name what is not there."""
        box = dict(nodes=TOY, input_low=[-1, -1], input_high=[1, 1], objective=[1],
                   bound=F(201, 100))
        halves = {"split": [0, 0], "below": {}, "above": {"slopes": [[0, [None, 0.5]]]}}
        proof = net_graph_proof_certificate(**box, hints=halves)["proof"]
        self.assertEqual(proof[:2], [{"ranges": True}, {"split": [1, 0]}])
        self.assertEqual(sum("backward" in n for n in proof), 3)
        tree = {"split": ["input", 1], "value": 0.25, "below": halves, "above": {}}
        proof = net_graph_proof_certificate(**box, hints=tree)["proof"]
        self.assertEqual(proof[0], {"split": [0, 1], "value": 0.25})
        self.assertEqual(sum("ranges" in n for n in proof), 2)
        for bad in ({"split": [1, 0], "below": {}, "above": {}}, {"slopes": [[0, [1]]]},
                    {"split": ["input", 0], "value": 1, "below": {}, "above": {}},
                    {"split": [0, 0], "below": tree, "above": {}}):
            with self.assertRaises(ValueError):
                net_graph_proof_certificate(**box, hints=bad)

    def test_many_boxes(self):
        """The bounds of many boxes at once are those of each box, but for single precision."""
        from englib_cert._box_search import Boxes
        near = dict(rtol=1e-5, atol=1e-5)
        gen = np.random.default_rng(3)
        for seed in range(12):
            nodes = random_graph(random.Random(seed), smooth=seed % 4 == 0)
            lo = gen.uniform(0, 0.5, (3, 16))
            hi = lo + gen.uniform(0, 0.5, (3, 16))
            S = Boxes(_expand(nodes, 16), lo[0], hi[0])
            low, up = S.ranges_of(lo, hi)
            C = gen.normal(size=(3, 2))
            val, last, _ = S.down(S.top, C, 0.0, 0.0, low, up, [None] * S.top, np.arange(3))
            for n in range(3):
                T = S.on(lo[n], hi[n])
                l, u = T.ranges()
                for a, b, c, d in zip(low, l, up, u):
                    self.assertTrue(np.allclose(a[n], b, **near) and np.allclose(c[n], d, **near))
                v = T.back(T.top, C[n:n + 1], 0.0, 0.0, l, u, T.auto)[0]
                self.assertTrue(np.allclose(val[n], v[0], **near))
                self.assertTrue(np.allclose(last[n], T.last, **near))

    def test_ties(self):
        """Where a ReLU's input goes as far below 0 as above, the rounding of the checker decides a
        slope: the ranges are then those of several choices, and the proofs name the slopes."""
        from englib_cert._box_search import Boxes
        # |x| + |y - 1/2| + |x + y - 1/2|, each size as two ReLUs, then twice the same difference
        W = [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [-1, -1]]
        nodes = [{"op": "dense", "weights": W, "bias": [0, 0, F(-1, 2), F(1, 2), F(-1, 2), F(1, 2)]},
                 {"op": "relu"},
                 {"op": "dense", "weights": [[1, 1, -1, -1, 0, 0], [-1, -1, 1, 1, 0, 0],
                                            [0, 0, 1, 1, -1, -1]], "bias": [0, 0, 0]},
                 {"op": "relu"}, {"op": "dense", "weights": [[1, 1, 1]], "bias": [0]}]
        S = Boxes(_expand(nodes, 2), [-1, 0], [1, 1])
        lo, hi = np.array([[-1.0, 0.0]]), np.array([[1.0, 1.0]])
        low, up = S.ranges_of(lo, hi)
        self.assertTrue(S.tied(low, up)[0])
        l, u, doubt = S.sure_ranges(lo, hi)
        self.assertTrue(doubt[1][0, :4].all())
        for a, b, c, d in zip(l, low, up, u):
            self.assertTrue((a <= b + 1e-6).all() and (c <= d + 1e-6).all())
        box = [v[0] for v in l], [v[0] for v in u]
        entry, _ = S.write((np.array([1.0]), np.zeros(2), 5.0), *box, None, None, 17,
                           {i: doubt[S.ops[i][1]][0] for i in S.bent})
        self.assertTrue({0, 1, 2, 3} <= {j for t in entry["slopes"] if t["op"] == 1
                                         for j in t["entries"]})

    def test_bounds_hold(self):
        """The ranges and the backward bounds hold at random inputs, whatever the slopes."""
        gen = np.random.default_rng(2)
        for seed in range(30):
            nodes = random_graph(random.Random(seed), smooth=seed % 3 == 0)
            S = _graph_backward.Graph(_expand(nodes, 16), [0] * 16, [1] * 16)
            low, up = S.ranges()
            x = gen.uniform(0, 1, (100, 16))
            vals = S.run(x)
            for v, l, u in zip(vals, low, up):
                self.assertTrue((v >= l - 1e-9).all() and (v <= u + 1e-9).all())
            C = gen.normal(size=(6, 2))
            bound = S.back(S.top, C, 0.0, 0.0, low, up,
                           lambda i, A, a, l, u: A * gen.uniform(-1, 2, A.shape))[0]
            self.assertTrue((vals[-1] @ C.T >= bound - 1e-9).all())
            exact = [float(v) for v in graph_eval(nodes, [F(float(a)) for a in x[0]])]
            self.assertTrue(np.allclose(exact, vals[-1][0]))


if __name__ == "__main__":
    unittest.main()
