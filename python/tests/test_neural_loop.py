"""Tests of the ``neural-loop`` producer (needs numpy; no checker needed)."""

import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (GraphCounterexample, neural_loop_certificate,  # noqa: E402
                         neural_loop_regions)
from englib_cert.neural_loop import _Loop, _PlantLoop  # noqa: E402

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


#: Two states and a command, with a product, a square, a sine, a cosine, an exponential and a
#: quotient: ``(x1 x2 + sin(x1) + u, x1² / 4 + cos(x2) - exp(x1 / 4) / (3 + x2))``.
MIXED = [
    {"op": "sparse", "rows": [[[0, 1]], [[1, 1]], [[0, F(1, 4)]], [[1, 1]]], "bias": [0, 0, 0, 3]},
    {"op": "sparse", "input": 1, "rows": [[[0, 1]]], "bias": [0]},
    {"op": "sparse", "input": 1, "rows": [[[1, 1]]], "bias": [0]},
    {"op": "mul", "inputs": [2, 3]}, {"op": "sin", "input": 2}, {"op": "add", "inputs": [4, 5]},
    {"op": "square", "input": 2}, {"op": "cos", "input": 3},
    {"op": "sparse", "input": 1, "rows": [[[2, 1]]], "bias": [0]}, {"op": "exp"},
    {"op": "sparse", "input": 1, "rows": [[[3, 1]]], "bias": [0]}, {"op": "reciprocal"},
    {"op": "mul", "inputs": [10, 12]},
    {"op": "sparse", "input": 6, "rows": [[[0, 1]], []], "bias": [0, 0]},
    {"op": "sparse", "input": 7, "rows": [[], [[0, F(1, 4)]]], "bias": [0, 0]},
    {"op": "sparse", "input": 8, "rows": [[], [[0, 1]]], "bias": [0, 0]},
    {"op": "sparse", "input": 13, "rows": [[], [[0, -1]]], "bias": [0, 0]},
    {"op": "sparse", "input": 0, "rows": [[[2, 1]], []], "bias": [0, 0]},
    {"op": "add", "inputs": [14, 15]}, {"op": "add", "inputs": [16, 17]},
    {"op": "add", "inputs": [18, 19]}, {"op": "add", "inputs": [20, 21]}]
#: A controller with two states, and coordinates.
TWO = dict(nodes=[{"op": "dense", "weights": [[-2, F(1, 2)]], "bias": [F(1, 8)]}, {"op": "tanh"}],
           basis=[[1, F(1, 2)], [-1, 1]])


def mixed(x, u):
    a, b = x[..., 0], x[..., 1]
    return np.stack([a * b + np.sin(a) + u, a * a / 4 + np.cos(b) - np.exp(a / 4) / (3 + b)], -1)


@unittest.skipIf(np is None, "numpy is not installed")
class Plants(unittest.TestCase):
    def points(self, n):
        rng = np.random.default_rng(1)
        T = np.array([[1, 0.5], [-1, 1]])
        for _ in range(n):
            z, w, e, d = (rng.uniform(-1, 1, 2) * s for s in (1, 0.1, 0.1, 0.2))
            yield T, z, rng.uniform(-0.1, 0.1, 1), e, d, w

    def test_step(self):
        """The graph of a step is the formula of the plant after the controller."""
        L = _PlantLoop(MIXED, None, TWO["nodes"], 2, [1, 1], [1], [1, 1], TWO["basis"])
        S = L.graph(([-1, -1], [1, 1]))
        for T, z, v, e, _, _ in self.points(20):
            x = T @ z
            y = mixed(x, np.tanh([-2, 0.5] @ (x + e) + 0.125) + v[0])
            out = S.run(np.concatenate([z, v, e])[None])[-1][0]
            self.assertTrue(np.allclose(T @ out, y))

    def test_period(self):
        """The three groups of outputs of a period, the slope compared with a difference."""
        h = 0.25
        L = _PlantLoop(MIXED, F(1, 4), TWO["nodes"], 2, [1, 1], [1], [1, 1], TWO["basis"])
        S = L.graph(([-1, -1], [1, 1], ([-1, -1], [1, 1])))
        for T, z, v, e, d, w in self.points(20):
            x, Ti = T @ z, np.linalg.inv(T)
            u = np.tanh([-2, 0.5] @ (x + e) + 0.125) + v[0]
            y = T @ (z + d)
            speed = mixed(y, u)
            t = 1e-5
            slope = (mixed(y + t * (speed + w), u) - mixed(y - t * (speed + w), u)) / (2 * t)
            want = np.concatenate([h * Ti @ speed, z + h * Ti @ mixed(x, u),
                                   z + h * Ti @ mixed(x, u) + h * h / 2 * Ti @ slope])
            out = S.run(np.concatenate([z, v, e, d, w])[None])[-1][0]
            self.assertTrue(np.allclose(out, want, atol=1e-8))

    def test_motions_stay(self):
        """Motions with a disturbance that jumps at every instant stay where the certificate
        says: the changes in the drift, the states in the regions."""
        loop = dict(plant=[{"op": "sin"}, {"op": "sparse", "rows": [[[0, 1], [1, 1]]],
                                           "bias": [0]}],
                    nodes=[{"op": "dense", "weights": [[-4]], "bias": [0]}, {"op": "tanh"},
                           {"op": "dense", "weights": [[F(3, 2)]], "bias": [0]}],
                    period=F(1, 10), disturbance=[F(1, 5)], measurement_error=[F(1, 50)])
        # node 1 is the sine of the state and of the command, which stays below 1 in size
        R = neural_loop_regions(start=([F(-1, 2)], [F(1, 2)]), max_regions=4, **loop)
        c = neural_loop_certificate(regions=R, limits=[([1], F(3, 5))], **loop)
        rng = np.random.default_rng(2)
        x = rng.choice([-0.5, 0.5], 400)
        for r in c["regions"]:
            lo, hi, a, b, p, q = (float(F(s[k][0])) for s in (r, r["drift"], r["during"])
                                  for k in ("low", "high"))
            self.assertTrue(((lo <= x) & (x <= hi)).all())
            u = np.sin(1.5 * np.tanh(-4 * (x + rng.uniform(-0.02, 0.02, 400))))
            start = x
            for _ in range(200):
                w = rng.choice([-0.2, 0.2], 400) if rng.random() < 0.3 else 0.2 * np.sign(x)
                x = x + (np.sin(x) + u + w) * 0.0005
                self.assertTrue(((a < x - start) & (x - start < b) & (p <= x) & (x <= q)).all())

    def test_refused(self):
        loop = dict(nodes=[{"op": "dense", "weights": [[-1]], "bias": [0]}])
        up = [{"op": "sparse", "rows": [[[0, 2], [1, 1]]], "bias": [0]}]
        one = [([-1], [1])]
        with self.assertRaises(GraphCounterexample):            # x' = 2 x - x(0)
            neural_loop_certificate(plant=up, period=F(1, 10), regions=one, **loop)
        with self.assertRaises(GraphCounterexample):            # x+ = 2 x - x + w
            neural_loop_certificate(plant=up, regions=one, disturbance=[F(1, 10)], **loop)
        with self.assertRaisesRegex(ValueError, "slope"):
            neural_loop_certificate(plant=up + [{"op": "relu"}], period=1, regions=one, **loop)
        with self.assertRaisesRegex(ValueError, "above 0"):
            neural_loop_certificate(plant=up, period=0, regions=one, **loop)
        with self.assertRaisesRegex(ValueError, "2 numbers"):
            neural_loop_certificate(plant=[{"op": "sin"}], regions=one, **loop)
        with self.assertRaisesRegex(ValueError, "give A and B"):
            neural_loop_certificate(regions=one, **loop)


if __name__ == "__main__":
    unittest.main()
