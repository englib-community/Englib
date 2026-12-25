#!/usr/bin/env python3
"""Bounds through leaky ReLUs of any slope and max pooling over groups. All data are invented.

A small detector reads a signal of eight samples. Its network:
- a 1-D convolution of width 3 to six features (a `sparse` node), then a leaky ReLU of slope
  1/10;
- a dense layer to four units, then a leaky ReLU of slope -1/2: a slope below 0, as a learned
  (parametric) slope may end up. It is not monotone, so its bounds come from its least value
  (at an end or at 0) and its greatest (at an end);
- max pooling over overlapping windows {0, 1}, {1, 2}, {2, 3} of the four units (`maxpool`
  with `groups`), then a global max over them (`globalMaxPool`): the score.
Its weights are random, of a fixed seed, as in a network before training.

For one recorded signal, the certificate bounds the score over every signal within DELTA of it
in each sample (a measurement error).

Results:
- accepted: the bounds on the score, rounded outward to 6 decimals;
- refused: a claim whose lower bound is above the one the method shows. A refusal says the
  proof failed, not that the claim is false.
The network is also run in Python at random signals of the box: a test of the producer, not a
proof; the certificate is the proof.

Usage:
    python3 leaky_maxpool_graph.py            # build, check, print a summary
    python3 leaky_maxpool_graph.py --write    # also refresh examples/certificates/

Question: How far can a measurement error move the score of a network with pooling?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import math
import random
import sys
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, graph_bounds, graph_eval, net_graph_bounds_certificate

#: The measurement error on each sample.
DELTA = Fraction(1, 20)
#: The recorded signal.
X0 = [Fraction(k, 8) for k in (1, 3, 6, 4, 2, -1, -3, 0)]
#: The slopes of the two leaky ReLUs below 0.
SLOPE_1 = Fraction(1, 10)
SLOPE_2 = Fraction(-1, 2)


def network(seed=7):
    """Random weights in multiples of 1/16."""
    rng = random.Random(seed)
    kernel = [Fraction(rng.randint(-16, 16), 16) for _ in range(3)]
    conv = {"op": "sparse",
            "rows": [[[i + j, kernel[j]] for j in range(3)] for i in range(6)],
            "bias": [Fraction(rng.randint(-4, 4), 16) for _ in range(6)]}
    dense = {"op": "dense",
             "weights": [[Fraction(rng.randint(-16, 16), 16) for _ in range(6)]
                         for _ in range(4)],
             "bias": [Fraction(rng.randint(-4, 4), 16) for _ in range(4)]}
    return [conv, {"op": "leakyRelu", "slope": SLOPE_1}, dense,
            {"op": "leakyRelu", "slope": SLOPE_2},
            {"op": "maxpool", "groups": [[0, 1], [1, 2], [2, 3]]},
            {"op": "globalMaxPool", "channels": 1}]


NODES = network()
LOW = [a - DELTA for a in X0]
HIGH = [a + DELTA for a in X0]


def cert(low, high):
    return net_graph_bounds_certificate(nodes=NODES, input_low=LOW, input_high=HIGH,
                                        output_low=low, output_high=high,
                                        name=f"leaky ReLU and max pooling, error {DELTA}")


LO, HI = graph_bounds(NODES, LOW, HIGH)
#: The claim: the bounds rounded outward to 6 decimals.
CLAIM = ([Fraction(math.floor(a * 10 ** 6), 10 ** 6) for a in LO],
         [Fraction(math.ceil(b * 10 ** 6), 10 ** 6) for b in HI])
GOOD = {"net_graph_bounds_leaky_maxpool": cert(*CLAIM)}
BAD = {"net_graph_bounds_leaky_maxpool_tight": cert([LO[0] + Fraction(1, 100)], CLAIM[1])}


def main() -> int:
    y0 = graph_eval(NODES, X0)
    print(f"score at the signal: {float(y0[0]):.4f}")
    print(f"score, error {DELTA}: {float(LO[0]):.4f} to {float(HI[0]):.4f}")
    rng = random.Random(1)
    runs = [graph_eval(NODES, [a + (b - a) * Fraction(rng.randint(0, 100), 100)
                               for a, b in zip(LOW, HIGH)]) for _ in range(200)]
    print(f"200 random signals: {float(min(r[0] for r in runs)):.4f} to "
          f"{float(max(r[0] for r in runs)):.4f}")
    ok_all = all(LO[0] <= r[0] <= HI[0] for r in runs)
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
