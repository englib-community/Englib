#!/usr/bin/env python3
"""How far from the best is the gain of a position servo?

A motor turns a load to a commanded angle. Sampled every 10 ms, its angle error θ (rad) and
speed ω (rad/s) follow ``θ⁺ = θ + 0.01 ω``, ``ω⁺ = 0.98 ω + 0.1 u`` (a forward-Euler model; the
numbers are invented). The controller is a state feedback ``u = F x``; it is judged by the cost
``Σ (100 θ² + ω² + 0.1 u²)``: errors are expensive, and so is current.

The optimal gain (the linear-quadratic regulator) comes from a Riccati equation solved in
floating point. The certificate does not trust it: the Lean checker proves that the rounded
gain costs at most ``x₀ᵀPx₀`` from every starting state, that **no** input sequence that
brings the motor to rest costs less than ``x₀ᵀPl x₀``, and so that the gain is within
``1 + gap`` of the best. A hand-tuned gain gets its own certificate, with a larger gap.

Refused: the hand-tuned gain with the optimal gain's gap, a lower bound raised by 1 %, and a
gain changed after its bound was computed.

Usage:
    python3 lqr_servo.py            # build, check, print a summary
    python3 lqr_servo.py --write    # also refresh examples/certificates/

Question: How far from the best is the gain of a position servo (LQR)?
Topic: Control
"""

from __future__ import annotations

import json
import sys
from copy import deepcopy
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, lqr_certificate, lqr_cost_bounds

A = [[1, F("0.01")], [0, F("0.98")]]
B = [[0], [F("0.1")]]
Q = [[100, 0], [0, 1]]
R = [[F("0.1")]]
HAND_TUNED = [[-20, -3]]      # a proportional-derivative gain chosen by hand
START = [1, 0]                # one radian of error, at rest


def scaled(M, s):
    """The matrix ``M`` of a certificate, every entry times ``s``."""
    return [[{"num": e["num"] * s.numerator, "den": e["den"] * s.denominator} for e in row]
            for row in M]


def main() -> int:
    best = lqr_certificate(A, B, Q, R)
    hand = lqr_certificate(A, B, Q, R, HAND_TUNED)
    small_gap = deepcopy(hand)
    small_gap["gap"] = best["gap"]
    raised = deepcopy(best)
    raised["Pl"] = scaled(best["Pl"], F(101, 100))
    changed = deepcopy(best)
    changed["F"][0][0] = {"num": -25, "den": 1}
    bad = {"lqr_hand_gap": small_gap, "lqr_lower_raised": raised, "lqr_gain_changed": changed}
    results = check([best, hand] + list(bad.values()))
    for name, c in (("optimal gain", best), ("hand-tuned gain", hand)):
        lo, hi = lqr_cost_bounds(c, START)
        gain = [float(F(e["num"], e["den"])) for e in c["F"][0]]
        gap = float(F(c["gap"]["num"], c["gap"]["den"]))
        print(f"{name:16s} F = {gain[0]:8.3f} {gain[1]:8.3f}   cost from 1 rad ≤ "
              f"{float(hi):8.2f} (best ≥ {float(lo):8.2f}), gap {gap:.3g}")
    names = ["lqr_servo_optimal", "lqr_servo_hand_tuned"] + \
        [f"(should fail) {k}" for k in bad]
    ok_all = True
    print()
    for name, res in zip(names, results):
        print(f"{name:34s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in [("valid_lqr_servo_optimal", best),
                        ("valid_lqr_servo_hand_tuned", hand)] + \
                [(f"invalid_{k}", c) for k, c in bad.items()]:
            (out / f"{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
