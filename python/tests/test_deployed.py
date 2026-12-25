"""Tests of the ``relu-deployed`` producer (no checker needed)."""

import random
import struct
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "python"), str(ROOT / "examples" / "python"),
                str(ROOT / "docs" / "ml-guide")]

import deployed_network as example  # noqa: E402
from englib_cert import (DeployedMarginError, ReluCounterexample,  # noqa: E402
                         dequantized_eval, relu_deployed_certificate, relu_float_gap)

CLIP = [([[1], [1]], [0, -1]), ([[1, -1]], [0])]        # x clipped to [0, 1]
ON = dict(layers=CLIP, input_low=[-1], input_high=[2], fmt="binary16")


def half(x: float) -> float:
    """``x`` rounded to binary16."""
    return struct.unpack("e", struct.pack("e", x))[0]


def run_half(net, x, rng):
    """One run in binary16, the terms of each sum in a random order."""
    for i, (w, b) in enumerate(net):
        out = []
        for row, bias in zip(w, b):
            terms = [half(float(a) * v) for a, v in zip(row, x)] + [float(bias)]
            rng.shuffle(terms)
            total = terms[0]
            for t in terms[1:]:
                total = half(total + t)
            out.append(total)
        x = out if i == len(net) - 1 else [max(0.0, v) for v in out]
    return x


class Deployed(unittest.TestCase):
    def test_bounds_are_those_claimed(self):
        c = relu_deployed_certificate(objective=[1], bound=F(11, 10), **ON)
        self.assertEqual((c["kind"], c["float"]), ("relu-deployed", {"format": "binary16"}))
        self.assertEqual(F(str(c["bound"])), F(11, 10))
        self.assertEqual([F(str(g)) for g in c["gap"]],
                         relu_float_gap(CLIP, [-1], [2], fmt="binary16"))

    def test_no_room_and_false(self):
        with self.assertRaises(DeployedMarginError):
            relu_deployed_certificate(objective=[1], bound=1, **ON)
        with self.assertRaises(ReluCounterexample):
            relu_deployed_certificate(objective=[1], bound=F(1, 2), **ON)

    def test_any_of(self):
        claims = [{"objective": [1], "bound": F(3, 5)}, {"inputs": [-1], "bound": F(-1, 2)}]
        c = relu_deployed_certificate(any_of=claims, **ON)
        self.assertEqual([F(str(v["bound"])) for v in c["anyOf"]], [F(3, 5), F(-1, 2)])

    def test_one_arithmetic(self):
        for how in ({}, {"fmt": "binary16", "integers": {}}, {"integers": {"layers": []}}):
            with self.assertRaises(ValueError):
                relu_deployed_certificate(layers=CLIP, input_low=[-1], input_high=[2],
                                          objective=[1], bound=2, **how)

    def test_runs_stay_within_the_claim(self):
        """Runs at random inputs of the box and on its upper edge, where the margin is least."""
        rng, q = random.Random(3), example.quantised(example.NET)
        gap = [float(F(str(g))) for g in example.HALF["gap"]]
        for i in range(1500):
            x = [half(rng.random()), 0.2998 if i % 2 else half(0.2998 * rng.random())]
            x[1] = half(x[1])
            n, a = run_half(example.NET, x, rng)
            self.assertLessEqual(a - n, 0)
            exact = [float(v) for v in example.relu_bounds(example.NET, x, x)[0]]
            for v, w, g in zip((n, a), exact, gap):
                self.assertLessEqual(abs(v - w), g)
            n, a = dequantized_eval(q["layers"], q["output_scales"][-1], [F(v) for v in x],
                                    q["input_scale"], q["input_min"], q["input_max"],
                                    q["rounding"])
            self.assertLessEqual(a - n, 0)


if __name__ == "__main__":
    unittest.main()
