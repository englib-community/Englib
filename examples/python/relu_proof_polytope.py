#!/usr/bin/env python3
"""A classifier proved on a polytope of inputs, with two claims at once. All data are invented.

A ReLU network with two inputs, two hidden layers of 8 neurons, two outputs and random float
weights (as a training run would leave them) is examined on the diamond |x₁| + |x₂| ≤ 1: the box
[-1, 1]² cut by four linear constraints. On a grid of the diamond, output 1 stays below output 0
by at least 0.09, and output 0 stays below 1.39. A proof by case splits with Farkas multipliers
(``relu-proof`` with ``inputConstraints`` and ``claims``) shows, for every input of the diamond,
both claims: y₁ − y₀ ≤ -0.05 (output 0 wins by a margin) and y₀ ≤ 1.5. On the whole box the first
claim is false (the corner region gives y₁ − y₀ > 0): the same proof without the constraints is
refused.

Usage:
    python3 relu_proof_polytope.py            # build, check, print a summary
    python3 relu_proof_polytope.py --write    # also refresh examples/certificates/

Question: Does the output of a neural network meet several linear claims for every input of a
polytope?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import copy
import json
import random
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, relu_eval, relu_proof_certificate

#: The box, and the diamond |x₁| + |x₂| ≤ 1 as four constraints a · x ≤ b.
LOW, HIGH = [-1, -1], [1, 1]
DIAMOND = [([1, 1], 1), ([1, -1], 1), ([-1, 1], 1), ([-1, -1], 1)]

#: The claims: y₁ − y₀ ≤ -1/20, and y₀ ≤ 3/2.
CLAIMS = [([-1, 1], F(-1, 20)), ([1, 0], F(3, 2))]


def random_net(seed=24, sizes=(2, 8, 8, 2)):
    """A network with random float weights (as a training run would leave them)."""
    rng = random.Random(seed)
    return [([[rng.uniform(-1, 1) for _ in range(m)] for _ in range(n)],
             [rng.uniform(-0.1, 0.1) for _ in range(n)]) for m, n in zip(sizes, sizes[1:])]


NET = random_net()


def grid(n=40, diamond=True):
    """The outputs on a grid of inputs (of the diamond, or of the whole box): what testing sees."""
    pts = [(F(-1) + F(2 * i, n), F(-1) + F(2 * j, n)) for i in range(n + 1) for j in range(n + 1)]
    if diamond:
        pts = [p for p in pts if abs(p[0]) + abs(p[1]) <= 1]
    return [relu_eval(NET, list(p)) for p in pts]


PROOF = relu_proof_certificate(layers=NET, input_low=LOW, input_high=HIGH, claims=CLAIMS,
                               input_constraints=DIAMOND,
                               name="random 2-8-8-2 on the diamond: output 0 wins, y0 at most 1.5")


def whole_box():
    """The same proof, claimed for the whole box: false, as the grid shows."""
    c = copy.deepcopy(PROOF)
    del c["inputConstraints"]
    c["name"] = "random 2-8-8-2 on the whole box: output 0 wins (false)"
    return c


GOOD = {"relu_proof_polytope_claims": PROOF}
BAD = {"relu_proof_polytope_whole_box": whole_box()}


def main() -> int:
    ys = grid()
    yb = grid(diamond=False)
    print(f"grid of the diamond: y1 - y0 at most {float(max(y[1] - y[0] for y in ys)):.4f}, "
          f"y0 at most {float(max(y[0] for y in ys)):.4f}")
    print(f"grid of the box: y1 - y0 at most {float(max(y[1] - y[0] for y in yb)):.4f}")
    lem = sum("lemma" in n for n in PROOF["nodes"])
    leaves = sum("leaves" in n for n in PROOF["nodes"])
    print(f"proof tree: {len(PROOF['nodes'])} nodes, {leaves} leaves, {lem} lemmas\n")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:46s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
