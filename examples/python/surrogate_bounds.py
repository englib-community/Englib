#!/usr/bin/env python3
"""Bounds on the outputs of neural network surrogates. All data are invented.

A ReLU network with one hidden layer interpolates the lift coefficient of a wing section between
angles of attack measured from 0° to 16°. For every angle from 0° to 12° its output stays between
0.15 and 1.40: interval propagation shows it after splitting the angles into 12 parts, not without.
An angle range beyond the measurements is refused. A second network, with two inputs and random
float weights, shows that weights are used exactly as stored.

Usage:
    python3 surrogate_bounds.py            # build, check, print a summary
    python3 surrogate_bounds.py --write    # also refresh examples/certificates/

Question: Do the outputs of a neural network stay within bounds for every input in a range?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import random
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, relu_bounds, relu_bounds_certificate, relu_eval

#: Measured lift coefficient against angle of attack (degrees). Invented.
ANGLES = [0, 4, 8, 12, 16]
LIFT = [F("0.20"), F("0.64"), F("1.06"), F("1.35"), F("1.10")]


def interpolant():
    """The piecewise linear interpolant of the measurements as a ReLU network:
    CL(α) = CL₀ + Σ (change of slope at αᵢ) · max(0, α − αᵢ), with α itself as max(0, α)."""
    slopes = [(LIFT[i + 1] - LIFT[i]) / (ANGLES[i + 1] - ANGLES[i]) for i in range(4)]
    hidden_w = [[1], [1], [1], [1]]
    hidden_b = [0, -4, -8, -12]
    out_w = [[slopes[0], slopes[1] - slopes[0], slopes[2] - slopes[1], slopes[3] - slopes[2]]]
    return [(hidden_w, hidden_b), (out_w, [LIFT[0]])]


LIFT_NET = interpolant()
assert all(relu_eval(LIFT_NET, [a])[0] == c for a, c in zip(ANGLES, LIFT))
TRAINING = [[a] for a in ANGLES]


def lift(high=12, splits=(12,), low_out=F("0.15"), high_out=F("1.40")):
    """The claim: 0.15 ≤ CL ≤ 1.40 for 0° ≤ α ≤ ``high``."""
    return relu_bounds_certificate(layers=LIFT_NET, input_low=[0], input_high=[high],
                                   splits=list(splits), output_low=[low_out],
                                   output_high=[high_out], training=TRAINING,
                                   name="lift coefficient surrogate")


def random_net(seed=1, sizes=(2, 8, 8, 1)):
    """A network with random float weights (as a training run would leave them)."""
    rng = random.Random(seed)
    return [([[rng.uniform(-1, 1) for _ in range(m)] for _ in range(n)],
             [rng.uniform(-0.1, 0.1) for _ in range(n)]) for m, n in zip(sizes, sizes[1:])]


RANDOM_NET = random_net()
MARGIN = F(1, 10 ** 6)


def random_bounds():
    """Computed bounds on [-1, 1]², split 4 × 4, widened by a margin for float inference."""
    lo, hi = relu_bounds(RANDOM_NET, [-1, -1], [1, 1], [4, 4])
    return relu_bounds_certificate(layers=RANDOM_NET, input_low=[-1, -1], input_high=[1, 1],
                                   splits=[4, 4], output_low=[a - MARGIN for a in lo],
                                   output_high=[b + MARGIN for b in hi], name="random 2-8-8-1")


GOOD = {"relu_bounds_lift": lift(), "relu_bounds_random": random_bounds()}
BAD = {"relu_bounds_lift_no_split": lift(splits=(1,)),
       "relu_bounds_lift_extrapolated": lift(high=20),
       "relu_bounds_lift_tight": lift(high_out=F("1.30"))}


def main() -> int:
    lo, hi = relu_bounds(LIFT_NET, [0], [12], [12])
    print(f"lift on 0°..12°: {float(lo[0]):.3f} to {float(hi[0]):.3f} (12 cells)\n")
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
