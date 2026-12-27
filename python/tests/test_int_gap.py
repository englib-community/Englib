"""Tests of the ``quantized-net-gap`` producer for integer network graphs (no checker needed; it
needs numpy)."""

import random
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from englib_cert import (graph_eval, int_graph_eval, quantize_graph,  # noqa: E402
                         quantized_graph_gap, quantized_graph_gap_certificate)
from englib_cert.neural_net_int_graph import (FIXED_LAWS, FLOAT32_LAWS,  # noqa: E402
                                              XNNPACK_LAW)

try:
    import numpy as np
except ImportError:
    np = None

EXACT = "onnx-qlinear-10"


def random_net(rng, law):
    """A 1 x 2 x 2 image; a convolution, a residual addition, a pooling and a dense layer, with
    activations drawn at random."""
    w = lambda: round(rng.uniform(-1, 1), 3)                                 # noqa: E731
    act = lambda: rng.choice([{}, {"activation": "relu"}, {"activation": "relu6"}])  # noqa: E731

    def conv(inputs, outputs, groups=1):
        return {"op": "conv2d", "channels": inputs, "height": 2, "width": 2, "groups": groups,
                "kernel": [[[[w()]] for _ in range(inputs // groups)] for _ in range(outputs)],
                "bias": [w() for _ in range(outputs)], **act()}
    nodes = [conv(1, 2), conv(2, 2, rng.choice([1, 2]))]
    if law not in FLOAT32_LAWS:
        nodes.append({"op": "add", "inputs": [1, 2], **act()})
    nodes.append({"op": rng.choice(["avgpool2d", "maxpool2d"]), "channels": 2, "height": 2,
                  "width": 2, "size": [1, 2], "stride": [1, 2]})
    nodes.append({"op": "dense", "weights": [[w() for _ in range(4)] for _ in range(2)],
                  "bias": [w(), w()], **act()})
    return nodes


def problem(rng, law):
    """The arguments of the producer for a random network, with ranges too narrow for some inputs of
    the box: then the clamps cut."""
    q = quantize_graph(random_net(rng, law), law=law,
                       inputs=[[rng.uniform(-0.5, 0.8) for _ in range(4)] for _ in range(12)])
    c = [rng.uniform(-0.6, 0.9) for _ in range(4)]
    r = rng.choice([0, 0.01, 0.1, 0.5])
    return dict(nodes=q["nodes"], reference=q["reference"], tensors=q["tensors"],
                input_scale=q["inputScale"], input_zero=q["inputZero"],
                input_low=[F(round(v - r, 4)) for v in c],
                input_high=[F(round(v + r, 4)) for v in c]), q


def differences(p, q, x):
    """The outputs of the integer network, as real numbers, less those of the original."""
    s, z = F(q["inputScale"]), q["inputZero"]
    k = [max(-128, min(127, z + round(v / s))) for v in x]
    u = [q["outputScale"] * (v - q["outputZero"]) for v in int_graph_eval(p["nodes"], k)]
    return [a - b for a, b in zip(u, graph_eval(p["reference"], x))]


@unittest.skipUnless(np, "needs numpy")
class Gap(unittest.TestCase):
    def test_against_runs(self):
        """No input of the box has a gap above the bound, whatever the law; the bound is not far
        above when the box is a point."""
        rng = random.Random(4)
        ratios = []
        for t in range(60):
            law = [*FIXED_LAWS, EXACT, *FLOAT32_LAWS][t % 7]
            p, q = problem(rng, law)
            gap, (gain,) = quantized_graph_gap(**p, margins=[(0, 1)])
            top = 0.0
            for _ in range(60):
                x = [rng.choice([a, b, a + (b - a) * F(rng.randint(0, 99), 99)])
                     for a, b in zip(p["input_low"], p["input_high"])]
                d = differences(p, q, x)
                for v, g in zip(d, gap):
                    self.assertLessEqual(abs(float(v)), g + 1e-9)
                self.assertLessEqual(float(d[1] - d[0]), gain + 1e-9)
                top = max([top, *(abs(float(v)) / g for v, g in zip(d, gap) if g)])
            ratios.append(top)
        self.assertGreater(sum(ratios) / len(ratios), 0.2)

    def test_certificate(self):
        """The fields, the numbers rounded up, and the steps of a split box."""
        p, _ = problem(random.Random(1), EXACT)
        c = quantized_graph_gap_certificate(**p, margins=[(1, 0)], splits=[3, 1, 1, 1], name="n")
        gap, (gain,) = quantized_graph_gap(**p, margins=[(1, 0)], splits=[3, 1, 1, 1])
        self.assertTrue(all(a >= g for a, g in zip(c["gap"], gap)))
        self.assertGreaterEqual(c["margins"][0]["bound"], gain)
        self.assertEqual([next(iter(st)) for st in c["proof"]],
                         ["split", "ranges", "backward", "split", "ranges", "backward", "ranges",
                          "backward"])
        self.assertEqual(len(c["proof"][2]["backward"]), 5)
        self.assertLessEqual(max(gap), max(quantized_graph_gap(**p)[0]) + 1e-9)

    def test_reference(self):
        """The reference is the original network, and each tensor has its scale."""
        rng = random.Random(7)
        nodes = random_net(rng, XNNPACK_LAW)
        q = quantize_graph(nodes, inputs=[[0, 0, 0, 0], [1, 1, 1, 1]], law=XNNPACK_LAW)
        self.assertEqual(q["tensors"][-1]["reference"], len(q["reference"]))
        self.assertEqual(q["tensors"][-1]["node"], len(q["nodes"]))
        self.assertEqual(len(q["tensors"]), len(nodes))


if __name__ == "__main__":
    unittest.main()
