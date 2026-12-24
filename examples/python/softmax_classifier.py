#!/usr/bin/env python3
"""How sure a small classifier stays when its inputs are perturbed. All data are invented.

A classifier of three classes reads four measured features. Its network:
- a dense layer to eight units with tanh;
- a dense layer to eight units with a sigmoid;
- a dense layer to three class scores, then a softmax, giving probabilities.
Its weights are random, of a fixed seed, as in a network before training.

For one measured sample, the certificate bounds the probabilities over every sample within
DELTA of it in each feature (a measurement error). The probability of the sample's class stays
above a threshold, so no such error changes the class.

Results:
- accepted: the bounds on the three probabilities for DELTA = 1/20 (class 0 at least the
  printed value, above 1/2);
- refused: the claim that class 0 stays above 0.99. The random runs stay above it, so it may be
  true, but interval propagation does not show it: a refusal says the proof failed, not that
  the claim is false;
- refused: the same claims with DELTA = 1/2, where interval propagation through three layers is
  too wide to show them.
The network is also run in Python at random samples of the box: a test of the producer, not a
proof; the certificate is the proof.

Usage:
    python3 softmax_classifier.py            # build, check, print a summary
    python3 softmax_classifier.py --write    # also refresh examples/certificates/

Question: Can a measurement error change the class a neural network gives?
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

#: The measurement error shown harmless, and one too large for this proof.
DELTA = Fraction(1, 20)
DELTA_BIG = Fraction(1, 2)
#: The measured sample.
X0 = [Fraction(3, 10), Fraction(-1, 2), Fraction(4, 5), Fraction(1, 10)]


def network(seed=5):
    """Random weights in multiples of 1/32; the class of the sample made class 0."""
    rng = random.Random(seed)

    def dense(n_in, n_out, scale):
        return {"op": "dense",
                "weights": [[Fraction(rng.randint(-32, 32), 32 * scale) for _ in range(n_in)]
                            for _ in range(n_out)],
                "bias": [Fraction(rng.randint(-8, 8), 32) for _ in range(n_out)]}

    nodes = [dense(4, 8, 1), {"op": "tanh"}, dense(8, 8, 1), {"op": "sigmoid"},
             dense(8, 3, Fraction(1, 4)), {"op": "softmax"}]
    p = graph_eval(nodes, X0)
    top = max(range(3), key=lambda k: p[k])
    W, b = nodes[4]["weights"], nodes[4]["bias"]
    W[0], W[top] = W[top], W[0]
    b[0], b[top] = b[top], b[0]
    return nodes


NODES = network()


def box(d):
    return [a - d for a in X0], [a + d for a in X0]


def cert(d, low=None, high=None):
    lo, hi = box(d)
    return net_graph_bounds_certificate(nodes=NODES, input_low=lo, input_high=hi,
                                        output_low=low, output_high=high,
                                        name=f"tanh-sigmoid-softmax classifier, error {d}")


LO, HI = graph_bounds(NODES, *box(DELTA))
#: The claim: the bounds rounded outward to 6 decimals.
CLAIM = ([Fraction(math.floor(a * 10 ** 6), 10 ** 6) for a in LO],
         [Fraction(math.ceil(b * 10 ** 6), 10 ** 6) for b in HI])
GOOD = {"net_graph_bounds_softmax": cert(DELTA, *CLAIM)}
BAD = {"net_graph_bounds_softmax_sure": cert(DELTA, [Fraction(99, 100), 0, 0], [1, 1, 1]),
       "net_graph_bounds_softmax_wide": cert(DELTA_BIG, [Fraction(1, 2), 0, 0], [1, 1, 1])}


def main() -> int:
    p0 = graph_eval(NODES, X0)
    big_lo, _ = graph_bounds(NODES, *box(DELTA_BIG))
    print("probabilities at the sample:", ", ".join(f"{float(a):.4f}" for a in p0))
    for k in range(3):
        print(f"class {k}, error {DELTA}: {float(LO[k]):.4f} to {float(HI[k]):.4f}")
    print(f"class 0, error {DELTA_BIG}: at least {float(big_lo[0]):.4f} (not enough)")
    rng = random.Random(1)
    lo, hi = box(DELTA)
    runs = [graph_eval(NODES, [a + (b - a) * Fraction(rng.randint(0, 100), 100)
                               for a, b in zip(lo, hi)]) for _ in range(200)]
    print(f"200 random samples: class 0 from {float(min(r[0] for r in runs)):.4f}")
    ok_all = LO[0] > Fraction(1, 2) and big_lo[0] < Fraction(1, 2) and all(
        LO[k] <= r[k] <= HI[k] for r in runs for k in range(3))
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    for name, res in zip(names, results):
        print(f"{name:50s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)[:120]}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
