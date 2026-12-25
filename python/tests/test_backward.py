"""Tests of the search by backward bounds behind ``relu-proof`` (needs numpy)."""

import random
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import ReluCounterexample, relu_eval, relu_proof_certificate  # noqa: E402

try:
    import numpy as np

    from englib_cert import _backward
except ImportError:
    np = None

TOY = [([[1, 1], [1, -1]], [0, 0]), ([[1, 1]], [0])]        # at most 2 on [-1, 1]²
CLIP = [([[1], [1]], [0, -1]), ([[1, -1]], [0])]            # x clipped to [0, 1]


def network(seed, sizes=(2, 6, 6, 2)):
    rng = random.Random(seed)
    return [([[F(rng.randint(-64, 64), 64) for _ in range(m)] for _ in range(n)],
             [F(rng.randint(-16, 16), 64) for _ in range(n)]) for m, n in zip(sizes, sizes[1:])]


def splits(cert):
    return sum("split" in n for n in cert["nodes"])


@unittest.skipIf(np is None, "numpy is not installed")
class Backward(unittest.TestCase):
    def prove(self, net, lo, hi, **claim):
        return relu_proof_certificate(layers=net, input_low=lo, input_high=hi, **claim)

    def test_toy(self):
        c = self.prove(TOY, [-1, -1], [1, 1], objective=[1], bound=F(201, 100))
        self.assertEqual([k for n in c["nodes"] for k in n],
                         ["split", "backward", "split", "backward", "backward"])

    def test_equality_goes_to_the_linear_programs(self):
        c = self.prove(TOY, [-1, -1], [1, 1], objective=[1], bound=2)
        self.assertTrue(any("leaf" in n for n in c["nodes"]))
        with self.assertRaises(ValueError):
            self.prove(TOY, [-1, -1], [1, 1], objective=[1], bound=2, search="bounds")

    def test_counterexample(self):
        with self.assertRaises(ReluCounterexample) as e:
            self.prove(TOY, [-1, -1], [1, 1], objective=[1], bound=F(19, 10), search="bounds")
        self.assertGreater(relu_eval(TOY, e.exception.input)[0], F(19, 10))

    def test_any_of(self):
        claims = [{"objective": [1], "bound": F(3, 5)}, {"inputs": [-1], "bound": F(-1, 2)}]
        c = self.prove(CLIP, [-1], [2], any_of=claims, search="bounds")
        self.assertTrue(any("weights" in b for n in c["nodes"] for b in n.get("backward", [])))
        with self.assertRaises(ReluCounterexample):
            self.prove(CLIP, [-1], [2], any_of=[claims[0], {"inputs": [-1], "bound": F(-7, 10)}])

    def test_options_of_the_linear_programs(self):
        for option in ({"lemmas": "root"}, {"input_constraints": [([1, 0], 1)]}):
            with self.assertRaises(ValueError):
                self.prove(TOY, [-1, -1], [1, 1], objective=[1], bound=3, search="bounds", **option)

    def test_bounds_hold_whatever_the_slopes(self):
        rng = np.random.default_rng(1)
        for seed in range(20):
            net = network(seed)
            S = _backward.Backward(net, [-1, -1], [1, 1])
            low, up = S.ranges()
            x = rng.uniform(-1, 1, (200, 2))
            z = x @ S.W[0].T + S.b[0]
            z = np.maximum(z, 0) @ S.W[1].T + S.b[1]
            self.assertTrue((z >= low[1] - 1e-9).all() and (z <= up[1] + 1e-9).all())
            C = rng.normal(size=(5, 2))
            val = S.back(C, 0.0, 0.0, 2, low, up,
                         lambda i, A, l, u: A * rng.uniform(-1, 2, A.shape))[0]
            self.assertTrue((S.run(x)[0] @ C.T >= val - 1e-9).all())

    def test_agrees_with_the_linear_programs(self):
        """The two searches find the same claims true and the same ones false."""
        same = 0
        for seed in range(25):
            net = network(seed, (2, 4, 4, 1))
            top = max(relu_eval(net, [F(i, 5), F(j, 5)])[0]
                      for i in range(-5, 6) for j in range(-5, 6))
            for bound in (top - F(1, 50), top + F(1, 10)):
                said = []
                for way in ("bounds", "lp"):
                    try:
                        self.prove(net, [-1, -1], [1, 1], objective=[1], bound=bound, search=way)
                        said.append(True)
                    except ReluCounterexample:
                        said.append(False)
                self.assertEqual(said[0], said[1], (seed, bound))
                same += 1
        self.assertEqual(same, 50)


if __name__ == "__main__":
    unittest.main()
