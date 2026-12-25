#!/usr/bin/env python3
"""Do bounds proved in exact arithmetic hold for a residual network run in binary16? All data
are invented.

A small classifier reads a 4 x 4 image (one channel). Its network:
- a 3 x 3 convolution to two channels, zero padding 1, then ReLU;
- a 3 x 3 convolution back to one channel, zero padding 1, added to the image (a residual
  connection), then a leaky ReLU of slope 1/8;
- 2 x 2 max pooling, then a dense layer to two scores.
Its weights are random multiples of 1/16, of a fixed seed, as in a network before training.

The network runs in IEEE 754 binary16 ("half precision"): every product, every sum and the
product of the leaky ReLU are rounded to nearest, in an order the certificate leaves free. For
one image, the certificate bounds the two scores over every image within DELTA of it in each
pixel, **as run in binary16**.

Results:
- accepted: the bounds of the checker in binary16, rounded outward to 4 decimals;
- refused: the bounds of the same network in exact arithmetic (from `graph_bounds`). They are
  too tight for a network that rounds: the run in binary16 may leave them. A refusal says the
  proof failed, not that the claim is false.
The network is also run in binary16 at random images of the box (exact rounding to nearest,
sums from left to right): a test of the producer, not a proof; the certificate is the proof.

Usage:
    python3 residual_graph_float.py            # build, check, print a summary
    python3 residual_graph_float.py --write    # also refresh examples/certificates/

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import math
import random
import sys
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, graph_bounds
from englib_cert.neural_net_graph_float import (graph_float_bounds, graph_float_eval,
                                                net_graph_float_bounds_certificate)

#: The floating-point format of the run.
FMT = "binary16"
#: The change allowed on each pixel.
DELTA = Fraction(1, 64)
#: The image, 4 x 4, row by row.
X0 = [Fraction(k, 16) for k in (3, 5, 8, 2, 1, 12, 9, 4, 0, 7, 15, 6, 2, 3, 5, 10)]
#: The slope of the leaky ReLU below 0.
SLOPE = Fraction(1, 8)


def network(seed=11):
    """Random weights in multiples of 1/16."""
    rng = random.Random(seed)

    def w():
        return Fraction(rng.randint(-16, 16), 16)

    conv1 = {"op": "conv2d", "channels": 1, "height": 4, "width": 4,
             "kernel": [[[[w() for _ in range(3)] for _ in range(3)]] for _ in range(2)],
             "bias": [w() / 4 for _ in range(2)], "padding": [1, 1]}
    conv2 = {"op": "conv2d", "channels": 2, "height": 4, "width": 4,
             "kernel": [[[[w() for _ in range(3)] for _ in range(3)] for _ in range(2)]],
             "bias": [w() / 4], "padding": [1, 1]}
    dense = {"op": "dense", "weights": [[w() for _ in range(4)] for _ in range(2)],
             "bias": [w() / 4 for _ in range(2)]}
    return [conv1, {"op": "relu"}, conv2, {"op": "add", "inputs": [0, 3]},
            {"op": "leakyRelu", "slope": SLOPE},
            {"op": "maxpool2d", "channels": 1, "height": 4, "width": 4, "size": [2, 2]},
            dense]


NODES = network()
LOW = [a - DELTA for a in X0]
HIGH = [a + DELTA for a in X0]


def cert(low, high):
    return net_graph_float_bounds_certificate(nodes=NODES, input_low=LOW, input_high=HIGH,
                                              fmt=FMT, output_low=low, output_high=high,
                                              name=f"residual CNN in {FMT}, change {DELTA}")


LO, HI = graph_float_bounds(NODES, LOW, HIGH, fmt=FMT)
EXACT_LO, EXACT_HI = graph_bounds(NODES, LOW, HIGH)
#: The claim: the bounds rounded outward to 4 decimals.
CLAIM = ([Fraction(math.floor(a * 10 ** 4), 10 ** 4) for a in LO],
         [Fraction(math.ceil(b * 10 ** 4), 10 ** 4) for b in HI])
GOOD = {"net_graph_float_bounds_residual_binary16": cert(*CLAIM)}
BAD = {"net_graph_float_bounds_residual_exact": cert(EXACT_LO, EXACT_HI)}


def main() -> int:
    y0 = graph_float_eval(NODES, X0, FMT)
    print(f"scores at the image, in {FMT}: {[round(float(v), 4) for v in y0]}")
    for k in range(len(LO)):
        print(f"score {k}: exact arithmetic {float(EXACT_LO[k]):.5f} to {float(EXACT_HI[k]):.5f};"
              f" in {FMT} {float(LO[k]):.5f} to {float(HI[k]):.5f}")
    rng = random.Random(1)
    # Images of the box made of binary16 numbers (multiples of 1/512 here).
    runs = [graph_float_eval(NODES, [a + (b - a) * Fraction(rng.randint(0, 16), 16)
                                     for a, b in zip(LOW, HIGH)], FMT) for _ in range(200)]
    ok_all = all(lo <= v <= hi for r in runs for v, lo, hi in zip(r, LO, HI))
    print(f"200 random images run in {FMT}: all within the bounds: {ok_all}")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"wrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:50s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:120]}")
        ok_all &= res.ok != name.startswith("(should fail)")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
