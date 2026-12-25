#!/usr/bin/env python3
"""A property of a neural network proved by case splits on its neurons. All data are invented.

A ReLU network with two inputs, two hidden layers of 8 neurons and random float weights (as a
training run would leave them) is examined on the box [-1, 1]². On a grid of inputs its output
stays between about -0.79 and 0.0101. Interval propagation (``relu-bounds``) shows only that it
stays below 0.45, even after splitting the box into 16 cells. A proof by case splits on the
phases of the neurons (``relu-proof``) shows that it stays below 0.02 and above -0.8 for every
input of the box. The claim that it stays below 0.01 is false (the input (-0.2, -0.15) gives
0.0101) and is refused.
The upper bound is proved in three ways:

- by linear bounds propagated back through the layers (``search="bounds"``, the default): the
  certificate holds the splits and some slopes, and the checker recomputes the bounds;
- by Farkas multipliers at the leaves (``search="lp"``), the shape of proof that complete verifiers
  can produce;
- by the same with lemmas: bounds on the hidden neurons proved once at the root and used by every
  leaf (``lemmas="root"``).

Usage:
    python3 relu_proof.py            # build, check, print a summary
    python3 relu_proof.py --write    # also refresh examples/certificates/

Question: Does the output of a neural network meet a linear property for every input of a box?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import copy
import json
import random
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, relu_bounds, relu_eval, relu_proof_certificate

#: The input box.
LOW, HIGH = [-1, -1], [1, 1]


def random_net(seed=1, sizes=(2, 8, 8, 1)):
    """A network with random float weights (as a training run would leave them)."""
    rng = random.Random(seed)
    return [([[rng.uniform(-1, 1) for _ in range(m)] for _ in range(n)],
             [rng.uniform(-0.1, 0.1) for _ in range(n)]) for m, n in zip(sizes, sizes[1:])]


NET = random_net()


def grid(n=40):
    """The outputs on a grid of (n + 1)² inputs: what testing sees."""
    return [relu_eval(NET, [F(-1) + F(2 * i, n), F(-1) + F(2 * j, n)])[0]
            for i in range(n + 1) for j in range(n + 1)]


#: The claims: output ≤ 0.02, and output ≥ -0.8 (that is, -output ≤ 0.8).
BOUNDS = relu_proof_certificate(layers=NET, input_low=LOW, input_high=HIGH, objective=[1],
                                bound=F(1, 50), search="bounds",
                                name="random 2-8-8-1, output at most 0.02, by backward bounds")
UPPER = relu_proof_certificate(layers=NET, input_low=LOW, input_high=HIGH, objective=[1],
                               bound=F(1, 50), search="lp",
                               name="random 2-8-8-1, output at most 0.02")
LOWER = relu_proof_certificate(layers=NET, input_low=LOW, input_high=HIGH, objective=[-1],
                               bound=F(4, 5), search="lp",
                               name="random 2-8-8-1, output at least -0.8")


UPPER_LEMMAS = relu_proof_certificate(layers=NET, input_low=LOW, input_high=HIGH, objective=[1],
                                      bound=F(1, 50), lemmas="root",
                                      name="random 2-8-8-1, output at most 0.02, with lemmas")


def too_tight():
    """The proof of the upper bound, claiming 0.01 instead: false, as the grid shows."""
    c = copy.deepcopy(UPPER)
    c["bound"] = 0.01
    c["name"] = "random 2-8-8-1, output at most 0.01 (false)"
    return c


GOOD = {"relu_proof_random_bounds": BOUNDS, "relu_proof_random_upper": UPPER,
        "relu_proof_random_lower": LOWER,
        "relu_proof_random_upper_lemmas": UPPER_LEMMAS}
BAD = {"relu_proof_random_too_tight": too_tight(),
       "relu_proof_random_bounds_too_tight": dict(BOUNDS, bound=0.01, name="Backward bounds, "
                                                  "output at most 0.01 (false)")}


def main() -> int:
    ys = grid()
    _, hi16 = relu_bounds(NET, LOW, HIGH, [4, 4])
    print(f"grid of 41 × 41 inputs: output from {float(min(ys)):.4f} to {float(max(ys)):.4f}")
    print(f"interval propagation, 16 cells: output at most {float(hi16[0]):.4f}")
    lem = sum("lemma" in n for n in UPPER_LEMMAS["nodes"])
    print(f"backward bounds: {len(BOUNDS['nodes'])} nodes, "
          f"{len(json.dumps(BOUNDS['nodes'])) / 1000:.1f} kB; "
          f"multipliers: {len(json.dumps(UPPER['nodes'])) / 1000:.1f} kB")
    print(f"proof trees: {len(UPPER['nodes'])} and {len(LOWER['nodes'])} nodes; with lemmas, "
          f"{len(UPPER_LEMMAS['nodes'])} nodes of which {lem} lemmas\n")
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
