"""Tests of the ``neural-loop`` producer (needs numpy; no checker needed)."""

import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (GraphCounterexample, neural_loop_certificate,  # noqa: E402
                         neural_loop_regions)
from englib_cert.neural_loop import _Loop  # noqa: E402

try:
    import numpy as np

    from englib_cert import _graph_backward
except ImportError:
    np = None

#: ``x+ = 1.5 x - tanh(x) + w``: unstable without the command.
ONE = dict(A=[[F(3, 2)]], B=[[1]], nodes=[{"op": "tanh"}, {"op": "dense", "weights": [[-1]],
                                                          "bias": [0]}])


@unittest.skipIf(np is None, "numpy is not installed")
class NeuralLoop(unittest.TestCase):
    def test_one_state(self):
        """On |x| <= 1 the next state is at most 1.5 - tanh(1) = 0.7385."""
        c = neural_loop_certificate(regions=[([-1], [1])], disturbance=[F(1, 5)], **ONE)
        self.assertEqual((c["kind"], len(c["proofs"])), ("neural-loop", 1))
        with self.assertRaises(GraphCounterexample) as e:
            neural_loop_certificate(regions=[([-1], [1])], disturbance=[F(3, 10)], **ONE)
        self.assertGreater(abs(e.exception.input[0]), F(9, 10))

    def test_regions_shrink(self):
        R = neural_loop_regions(start=([-1], [1]), disturbance=[F(1, 100)], **ONE)
        self.assertGreater(len(R), 3)
        self.assertTrue(all(a[1][0] > b[1][0] for a, b in zip(R, R[1:])))
        c = neural_loop_certificate(regions=R, limits=[([1], 1)], **ONE,
                                    disturbance=[F(1, 100)])
        self.assertEqual(len(c["proofs"]), len(R))
        with self.assertRaisesRegex(ValueError, "region 0"):
            neural_loop_certificate(regions=R, limits=[([1], F(1, 2))], **ONE)

    def test_the_graph_is_the_loop(self):
        """The graph of a step gives the next state, in the coordinates of the basis."""
        rng = np.random.default_rng(0)
        q = [[[F(int(a), 16) for a in row] for row in rng.integers(-16, 17, s)]
             for s in ((3, 3), (3, 2), (2, 3), (3, 3))]
        A, B, K, T = q
        for i in range(3):
            T[i][i] += 3
        nodes = [{"op": "dense", "weights": K, "bias": [F(1, 4), 0]}, {"op": "tanh"}]
        c = [F(1, 3), 0, -1]
        L = _Loop(A, B, nodes, [1] * 3, [1] * 2, [1] * 3, T, c)
        S = _graph_backward.Graph(L.ops, *L.box(([-1] * 3, [1] * 3)))
        A, B, K, T = (np.array(m, float) for m in q)
        for _ in range(20):
            z, w, v, e = (rng.uniform(-1, 1, n) for n in (3, 3, 2, 3))
            x = T @ z
            u = np.tanh(K @ (x + e) + [0.25, 0])
            y = A @ x + B @ (u + v) + w + np.array(c, float)
            out = S.run(np.concatenate([z, w, v, e])[None])[-1][0]
            self.assertTrue(np.allclose(T @ out, y))

    def test_basis(self):
        with self.assertRaisesRegex(ValueError, "no inverse"):
            neural_loop_certificate(regions=[([-1, -1], [1, 1])], A=[[0, 0], [0, 0]],
                                    B=[[1], [0]], basis=[[1, 1], [1, 1]],
                                    nodes=[{"op": "dense", "weights": [[0, 0]], "bias": [0]}])


if __name__ == "__main__":
    unittest.main()
