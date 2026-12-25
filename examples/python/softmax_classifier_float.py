#!/usr/bin/env python3
"""How sure is a small classifier run in binary32, softmax included? All data are invented.

A small classifier reads four measurements of a part and gives the probabilities of three
classes. Its network: a dense layer to eight values, ReLU, a dense layer to three scores, then a
softmax. Its weights are random multiples of 1/16, of a fixed seed, as in a network before
training.

The network runs in IEEE 754 binary32: every product and every sum is rounded to nearest, in
an order the certificate leaves free. The softmax subtracts the largest score from each score
(rounded), takes the exponential of each from the math library, sums them in any order and
divides each by the sum (rounded). How accurate the library's exponential is cannot be proved
by the checker: the certificate **declares** it (`library`), here 4 unit roundoffs, which a
library documented to be within 2 units in the last place meets. The bounds are proved **if the
library meets that declared accuracy**; the checker says so in its report.

For one part, the certificate bounds the three probabilities over every part within DELTA of it
in each measurement, as run in binary32.

Results:
- accepted: the bounds of the checker, rounded outward to 4 decimals, with the declared
  accuracy of the exponential;
- refused: the same bounds with an exponential declared far less accurate (2^20 unit
  roundoffs, a relative error of about 6 %): the bounds are too tight for such a library. A
  refusal says the proof failed, not that the claim is false.
The network is also run in binary32 at random parts of the box (rounding to nearest, sums from
left to right, the exponential of Python's math rounded to binary32): a test of the producer,
not a proof; the certificate is the proof.

Usage:
    python3 softmax_classifier_float.py            # build, check, print a summary
    python3 softmax_classifier_float.py --write    # also refresh examples/certificates/

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import math
import random
import sys
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check
from englib_cert.neural_net_graph_float import (graph_float_bounds, graph_float_eval,
                                                net_graph_float_bounds_certificate)

#: The floating-point format of the run.
FMT = "binary32"
#: The declared accuracy of the library's exponential, in unit roundoffs of FMT (an
#: assumption: 2 k for a library documented to be within k units in the last place).
LIBRARY = {"exp": 4, "subtractMax": True}
#: A far less accurate exponential, for the refused certificate.
POOR_LIBRARY = {"exp": 2 ** 20, "subtractMax": True}
#: The change allowed on each measurement.
DELTA = Fraction(1, 100)
#: The measurements of the part.
X0 = [Fraction(k, 16) for k in (12, 5, 9, 3)]


def network(seed=7):
    """Random weights in multiples of 1/16."""
    rng = random.Random(seed)

    def w():
        return Fraction(rng.randint(-24, 24), 16)

    hidden = {"op": "dense", "weights": [[w() for _ in range(4)] for _ in range(8)],
              "bias": [w() / 4 for _ in range(8)]}
    scores = {"op": "dense", "weights": [[w() for _ in range(8)] for _ in range(3)],
              "bias": [w() / 4 for _ in range(3)]}
    return [hidden, {"op": "relu"}, scores, {"op": "softmax"}]


NODES = network()
LOW = [a - DELTA for a in X0]
HIGH = [a + DELTA for a in X0]


def cert(low, high, library):
    return net_graph_float_bounds_certificate(
        nodes=NODES, input_low=LOW, input_high=HIGH, fmt=FMT, output_low=low,
        output_high=high, library=library,
        name=f"MLP classifier with softmax in {FMT}, change {DELTA}")


LO, HI = graph_float_bounds(NODES, LOW, HIGH, fmt=FMT, library=LIBRARY)
#: The claim: the bounds rounded outward to 4 decimals.
CLAIM = ([Fraction(math.floor(a * 10 ** 4), 10 ** 4) for a in LO],
         [Fraction(math.ceil(b * 10 ** 4), 10 ** 4) for b in HI])
GOOD = {"net_graph_float_bounds_softmax_binary32": cert(*CLAIM, LIBRARY)}
BAD = {"net_graph_float_bounds_softmax_poor_exp": cert(*CLAIM, POOR_LIBRARY)}


def main() -> int:
    y0 = graph_float_eval(NODES, X0, FMT, library=LIBRARY)
    print(f"probabilities at the part, in {FMT}: {[round(float(v), 4) for v in y0]}")
    for k in range(len(LO)):
        print(f"class {k}: {float(LO[k]):.5f} to {float(HI[k]):.5f}")
    rng = random.Random(1)
    runs = [graph_float_eval(NODES, [a + (b - a) * Fraction(rng.randint(0, 64), 64)
                                     for a, b in zip(LOW, HIGH)], FMT, library=LIBRARY)
            for _ in range(200)]
    ok_all = all(lo <= v <= hi for r in runs for v, lo, hi in zip(r, LO, HI))
    print(f"200 random parts run in {FMT}: all within the bounds: {ok_all}")
    plo, phi = graph_float_bounds(NODES, LOW, HIGH, fmt=FMT, library=POOR_LIBRARY)
    print("with the poor exponential: " + ", ".join(
        f"class {k} {float(a):.5f} to {float(b):.5f}" for k, (a, b) in enumerate(zip(plo, phi))))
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
