#!/usr/bin/env python3
"""A neural surrogate that must respect the physics: monotonicity and a Lipschitz bound. All data
are invented.

A small network stands in for a slow model of the heat lost through a wall. Its three inputs
are scaled to [0, 1]:
- the difference of temperature across the wall;
- the speed of the wind outside;
- the thickness of the insulation.
The heat lost must grow with the first two and fall with the third. A surrogate that broke this
somewhere in its range would mislead an optimiser into thinner insulation, or worse.

The network has a tanh layer of eight units, a ReLU layer of four, and one output. Its weights
are random, of a fixed seed, with the signs a monotone network has (as constrained training
gives them). The certificate shows, over the whole box [0, 1]³:
- the output grows with the temperature difference and the wind, and falls with the thickness;
- a Lipschitz bound: the output changes by at most Σ_j L_j |Δx_j|.

Results:
- accepted: the three monotonicities and the Lipschitz bounds;
- refused: the claim that the output grows with the thickness;
- refused: Lipschitz bounds halved.
The network is also run in Python on random pairs of inputs: a test of the producer, not a
proof; the certificate is the proof.

Usage:
    python3 monotone_surrogate.py            # build, check, print a summary
    python3 monotone_surrogate.py --write    # also refresh examples/certificates/

Question: Does a neural surrogate respect the trends its physics demands?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import random
import sys
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, graph_eval, graph_slopes,
                         net_graph_slopes_certificate)

#: The sign each input must have on the output: +1 grows, −1 falls.
SIGNS = [1, 1, -1]
NAMES = ["temperature difference", "wind speed", "insulation thickness"]
LOW, HIGH = [0, 0, 0], [1, 1, 1]


def network(seed=11):
    """Random magnitudes in multiples of 1/16. Layer 1 has the input signs, the later layers
    nonnegative weights, so the output follows the signs of the inputs."""
    rng = random.Random(seed)

    def mag():
        return Fraction(rng.randint(1, 16), 16)

    W1 = [[s * mag() for s in SIGNS] for _ in range(8)]
    W2 = [[mag() for _ in range(8)] for _ in range(4)]
    W3 = [[mag() for _ in range(4)]]
    return [
        {"op": "dense", "weights": W1, "bias": [Fraction(rng.randint(-8, 8), 16)
                                                 for _ in range(8)]},
        {"op": "tanh"},
        {"op": "dense", "weights": W2, "bias": [Fraction(rng.randint(-8, 8), 16)
                                                 for _ in range(4)]},
        {"op": "relu"},
        {"op": "dense", "weights": W3, "bias": [0]},
    ]


NODES = network()
MONO = [{"output": 0, "input": j, "direction": "increasing" if s > 0 else "decreasing"}
        for j, s in enumerate(SIGNS)]


def cert(lipschitz=True, monotone=MONO, name="heat-loss surrogate"):
    return net_graph_slopes_certificate(nodes=NODES, input_low=LOW, input_high=HIGH,
                                        lipschitz=lipschitz, monotone=monotone, name=name)


GOOD = {"net_graph_slopes_surrogate": cert()}
L = GOOD["net_graph_slopes_surrogate"]["lipschitz"]
BAD = {"net_graph_slopes_surrogate_wrong_sign": cert(
           lipschitz=None, monotone=[{"output": 0, "input": 2, "direction": "increasing"}]),
       "net_graph_slopes_surrogate_tight": cert(
           lipschitz=[[str(Fraction(v) / 2) for v in L[0]]], monotone=None)}


def main() -> int:
    SL, SH = graph_slopes(NODES, LOW, HIGH)
    for j, name in enumerate(NAMES):
        print(f"slope with respect to {name}: {float(SL[0][j]):.4f} to {float(SH[0][j]):.4f}")
    Lf = [Fraction(v) for v in L[0]]
    rng = random.Random(2)
    ok_all = True
    for _ in range(200):
        x = [Fraction(rng.randint(0, 100), 100) for _ in range(3)]
        y = [Fraction(rng.randint(0, 100), 100) for _ in range(3)]
        d = graph_eval(NODES, y)[0] - graph_eval(NODES, x)[0]
        ok_all &= abs(d) <= sum(a * abs(q - p) for a, p, q in zip(Lf, x, y))
        z = list(x)
        z[0] += Fraction(1, 100) if z[0] < 1 else 0
        ok_all &= graph_eval(NODES, z)[0] >= graph_eval(NODES, x)[0]
    print(f"200 random pairs within the Lipschitz bound, monotone in the first input: {ok_all}")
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
