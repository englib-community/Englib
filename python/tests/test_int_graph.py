"""Tests of the ``quantized-graph-proof`` producer (no checker needed; the search needs numpy)."""

import itertools
import random
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (IntGraphCounterexample, fixed_point_multiplier,  # noqa: E402
                         int_graph_eval, quantize_graph, quantized_graph_proof_certificate,
                         requantize)
from englib_cert.neural_net_int_graph import (AVERAGE_LAW, FIXED_LAWS,  # noqa: E402
                                              _expand, _run)

try:
    import numpy as np

    from englib_cert import _int_graph_backward
except ImportError:
    np = None

HALF = 2 ** 30


def rescale(rng, n, laws):
    """A random requantisation of ``n`` entries by factors between 1/64 and 1/2."""
    law = rng.choice(laws)
    o = {"op": "requantize", "law": law, "outputZero": rng.randint(-3, 3)}
    k = rng.choice([1, n])
    if law == AVERAGE_LAW:
        return dict(o, divisor=[rng.randint(2, 9) for _ in range(k)])
    if law in FIXED_LAWS:
        return dict(o, multiplier=[rng.choice([HALF, rng.randint(HALF, 2 ** 31 - 1)])
                                   for _ in range(k)], shift=[rng.randint(-5, 0) for _ in range(k)])
    return dict(o, multiplier=[f"{rng.randint(1, 63)}/128" for _ in range(k)])


def random_net(rng):
    """Two inputs, seen as a 1 x 1 x 2 image; convolution, residual addition, maximum, dense layer."""
    laws = [*FIXED_LAWS, AVERAGE_LAW, "onnx-qlinear-10", "onnxruntime-float32-1.20"]
    w = lambda: rng.randint(-9, 9)                                           # noqa: E731
    return [
        {"op": "conv2d", "channels": 1, "height": 1, "width": 2, "padding": [0, 1, 0, 0],
         "kernel": [[[[w(), w()]]] for _ in range(2)], "bias": [w(), w()], "inputZero": w()},
        rescale(rng, 4, laws), {"op": "clamp", "min": -2, "max": rng.randint(1, 4)},
        {"op": "conv2d", "channels": 2, "height": 1, "width": 2, "groups": 2,
         "kernel": [[[[w()]]], [[[w()]]]], "bias": [w(), w()]},
        rescale(rng, 4, laws), {"op": "add", "inputs": [3, 5]},
        {"op": "maxpool2d", "channels": 2, "height": 1, "width": 2, "size": [1, 2]},
        {"op": "dense", "weights": [[w(), w()], [w(), w()]], "bias": [w(), w()]},
        rescale(rng, 2, laws)]


class Laws(unittest.TestCase):
    def test_nearest(self):
        """The laws with one rounding, against the rounding of an exact fraction."""
        rng = random.Random(1)
        for _ in range(2000):
            x, M, s = rng.randint(-2 ** 20, 2 ** 20), rng.randint(HALF, 2 ** 31 - 1), \
                rng.randint(-12, 3)
            M = rng.choice([M, HALF, 3 * HALF // 2])
            v = F(x * M) * F(2) ** (s - 31)
            up = (v + F(1, 2)).__floor__()
            for law in FIXED_LAWS:
                y = requantize(law, x, multiplier=M, shift=s)
                if "single" in law:
                    self.assertEqual(y, up)
                self.assertLessEqual(abs(y - v), 1)
            self.assertEqual(requantize("onnx-qlinear-10", x, multiplier=v / x if x else 1),
                             round(v))
            n = rng.randint(1, 50)
            a = abs(F(x, n))
            self.assertEqual(requantize(AVERAGE_LAW, x, divisor=n),
                             (1 if x > 0 else -1) * (a + F(1, 2)).__floor__())

    def test_two_roundings(self):
        """By hand: the factor 1/4 at −2 and at 1."""
        for lib, tag in (("litert", "2.18"), ("cmsis-nn", "7.0")):
            for how, want in (("double", (-1, 1)), ("single", (0, 0))):
                law = f"{lib}-{how}-rounding-{tag}"
                got = tuple(requantize(law, x, multiplier=HALF, shift=-1) for x in (-2, 1))
                self.assertEqual(got, want)

    def test_float32(self):
        law = "onnxruntime-float32-1.20"
        self.assertEqual(requantize(law, 2 ** 24 + 1, multiplier=1), 2 ** 24)
        self.assertEqual(requantize(law, 5, multiplier=F(1, 2)), 2)
        with self.assertRaises(ValueError):
            requantize(law, 5, multiplier=F(1, 3))

    def test_multiplier(self):
        for f in (F(1, 3), F(1), F(7, 2), F(1, 1000), 1 - F(1, 2 ** 40)):
            M, s = fixed_point_multiplier(f)
            self.assertTrue(HALF <= M < 2 ** 31)
            self.assertLessEqual(abs(F(M, 2 ** 31) * F(2) ** s / f - 1), F(1, 2 ** 31))


class Networks(unittest.TestCase):
    def test_convolution(self):
        """Against the definition: groups, strides, padding at the zero point."""
        rng = random.Random(2)
        C, H, W, z = 4, 5, 4, 3
        K = [[[[rng.randint(-5, 5) for _ in range(2)] for _ in range(3)] for _ in range(2)]
             for _ in range(6)]
        o = {"op": "conv2d", "channels": C, "height": H, "width": W, "groups": 2, "stride": [2, 1],
             "padding": [1, 0, 2, 1], "kernel": K, "bias": list(range(6)), "inputZero": z}
        x = [rng.randint(-9, 9) for _ in range(C * H * W)]

        def at(c, i, j):
            return x[(c * H + i) * W + j] if 0 <= i < H and 0 <= j < W else z
        want = [k + sum(K[k][c][a][b] * (at(k // 3 * 2 + c, 2 * r + a - 1, s + b) - z)
                        for c in range(2) for a in range(3) for b in range(2))
                for k in range(6) for r in range((H + 3 - 3) // 2 + 1) for s in range(W + 1 - 1)]
        self.assertEqual(int_graph_eval([o], x), want)

    def test_quantize(self):
        """The integer network follows the floating-point one within a few steps of its output."""
        rng = random.Random(3)
        fr = lambda: rng.uniform(-0.5, 0.5)                                  # noqa: E731
        nodes = [{"op": "conv2d", "channels": 1, "height": 4, "width": 4, "padding": [1, 1, 1, 1],
                  "kernel": [[[[fr() for _ in range(3)] for _ in range(3)]] for _ in range(2)],
                  "bias": [0.1, 0.2], "activation": "relu6"},
                 {"op": "conv2d", "channels": 2, "height": 4, "width": 4, "groups": 2,
                  "kernel": [[[[fr()]]], [[[fr()]]]], "bias": [0, 0]},
                 {"op": "add", "inputs": [1, 2], "activation": "relu"},
                 {"op": "avgpool2d", "channels": 2, "height": 4, "width": 4, "size": [2, 2],
                  "stride": [2, 2]},
                 {"op": "dense", "weights": [[fr() for _ in range(8)] for _ in range(3)],
                  "bias": [0, 0.1, -0.1]}]
        from englib_cert.neural_net_int_graph import _float_run
        xs = [[rng.random() for _ in range(16)] for _ in range(30)]
        for law in (*FIXED_LAWS, "onnx-qlinear-10"):
            q = quantize_graph(nodes, inputs=xs, law=law)
            for x in xs[:8]:
                xi = [round(a / float(q["inputScale"])) + q["inputZero"] for a in x]
                y = int_graph_eval(q["nodes"], xi)
                real = [float(q["outputScale"]) * (a - q["outputZero"]) for a in y]
                for a, b in zip(real, _float_run(nodes, x)[-1]):
                    self.assertLessEqual(abs(a - b), 6 * float(q["outputScale"]))
        with self.assertRaises(ValueError):
            quantize_graph(nodes, inputs=xs, law="onnxruntime-float32-1.20")


@unittest.skipIf(np is None, "numpy is not installed")
class Proofs(unittest.TestCase):
    def test_against_every_input(self):
        """On random networks the greatest value of a claim is proved, and one less is refuted."""
        rng = random.Random(4)
        for _ in range(40):
            nodes = random_net(rng)
            lo = [rng.randint(-9, 5) for _ in range(2)]
            hi = [a + rng.randint(0, 6) for a in lo]
            ops = _expand(nodes, 2)
            ys = [_run(ops, x)[-1] for x in
                  itertools.product(*(range(a, b + 1) for a, b in zip(lo, hi)))]
            c = [rng.randint(-2, 2) for _ in range(2)]
            top = max(sum(a * b for a, b in zip(c, y)) for y in ys)
            box = dict(nodes=nodes, input_low=lo, input_high=hi)
            self.assertTrue(quantized_graph_proof_certificate(**box, claims=[(c, top)])["proof"])
            with self.assertRaises(IntGraphCounterexample) as e:
                quantized_graph_proof_certificate(**box, claims=[(c, top - 1)])
            self.assertEqual(int_graph_eval(nodes, e.exception.input), e.exception.output)

    def test_bounds_hold(self):
        """The ranges and the backward bounds hold on every input, whatever the slopes."""
        rng, gen = random.Random(5), np.random.default_rng(5)
        for _ in range(40):
            nodes = random_net(rng)
            ops = _expand(nodes, 2)
            G = _int_graph_backward.Graph(ops, [-6, -6], [5, 5])
            xs = list(itertools.product(range(-6, 6), repeat=2))
            runs = [_run(ops, x) for x in xs]
            self.assertTrue((G.run(np.array(xs, float)) == [r[-1] for r in runs]).all())
            bs = G.ranges(G.forward())
            for i, (l, u) in enumerate(bs):
                v = np.array([r[i] for r in runs])
                self.assertTrue((v >= l).all() and (v <= u).all())
            C = gen.integers(-3, 4, (5, 2)).astype(float)
            part = {i: (gen.uniform(-1, 2, G.sizes[op[1]]), gen.uniform(-1, 2, G.sizes[op[1]]))
                    for i, op in enumerate(G.ops) if op[0] == "clamp"}
            take = {4: gen.uniform(-1, 1, (1, 4))}
            for kw in ({}, {"part": part, "take": take}):
                low = G.back(G.top, C, 0.0, bs, **kw)[0]
                y = np.array([r[-1] for r in runs], float)
                self.assertTrue((y @ C.T >= low - 1e-6).all())

    def test_claims(self):
        nodes = [{"op": "scale", "factor": 1}]
        box = dict(nodes=nodes, input_low=[1], input_high=[7])
        c = quantized_graph_proof_certificate(**box, claims=[[([1], -1), ([-1], -1)], ([1], 7)],
                                              samples=[([3], [3])])
        self.assertEqual(c["claims"][0], {"anyOf": [{"objective": [1], "bound": -1},
                                                    {"objective": [-1], "bound": -1}]})
        with self.assertRaises(IntGraphCounterexample):
            quantized_graph_proof_certificate(nodes=nodes, input_low=[-1], input_high=[7],
                                              claims=[[([1], -1), ([-1], -1)]])
        with self.assertRaises(ValueError):
            quantized_graph_proof_certificate(**box, claims=[])


if __name__ == "__main__":
    unittest.main()
