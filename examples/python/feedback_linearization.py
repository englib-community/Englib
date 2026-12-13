#!/usr/bin/env python3
"""Can a feedback make a nonlinear positioning arm exactly linear?

An arm turns against a hardening spring, and its motor delivers torque with a lag:

    angle   x0' = x1
    speed   x1' = −x0 − x0³ + x2         (spring −x0 − x0³, motor torque x2)
    torque  x2' = −x2 + u                 (the motor's lag; u is the command)

In the coordinates angle, speed and acceleration, ``z = (x0, x1, −x0 − x0³ + x2)``, the
command ``u = x2 + x1 + 3 x0² x1 + v`` cancels the spring and the lag: ``z0' = z1``,
``z1' = z2``, ``z2' = v``, exactly, whatever the motion. The Lean checker proves this
identity as polynomials. With ``v = −8 z0 − 12 z1 − 6 z2`` (three poles at −2) and a
Lyapunov certificate of the linear loop, the angle, speed and acceleration of the nonlinear
arm decay exponentially (Slotine and Li, chapter 6).

Refused: a feedback that forgets the spring's term ``3 x0² x1`` (the coefficient of that
monomial is named), a gain changed after the Lyapunov certificate of the linear loop was
made, and a coordinate that uses the new input.

The numbers are invented for the example.

Usage:
    python3 feedback_linearization.py            # build, check, print a summary
    python3 feedback_linearization.py --write    # also refresh examples/certificates/

Question: Can a feedback make a nonlinear arm exactly linear?
Topic: Control
"""

from __future__ import annotations

import json
import sys
from copy import deepcopy

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, feedback_linearization_certificate

F = [{(0, 1, 0): 1}, {(1, 0, 0): -1, (3, 0, 0): -1, (0, 0, 1): 1}, {(0, 0, 1): -1}]
G = [[{}], [{}], [{(0, 0, 0): 1}]]
ALPHA = [{(0, 0, 1): 1, (0, 1, 0): 1, (2, 1, 0): 3}]
BETA = [[{(0, 0, 0): 1}]]
T = [{(1, 0, 0): 1}, {(0, 1, 0): 1}, {(1, 0, 0): -1, (3, 0, 0): -1, (0, 0, 1): 1}]
A = [[0, 1, 0], [0, 0, 1], [0, 0, 0]]
B = [[0], [0], [1]]
K = [[-8, -12, -6]]


def main() -> int:
    good = feedback_linearization_certificate(F, G, ALPHA, BETA, T, A, B, K)
    forgot = feedback_linearization_certificate(F, G, [{(0, 0, 1): 1, (0, 1, 0): 1}], BETA,
                                                T, A, B)
    changed = deepcopy(good)
    changed["K"] = [[{"num": 8, "den": 1}, {"num": -12, "den": 1}, {"num": -6, "den": 1}]]
    uses_v = deepcopy(good)
    uses_v["T"][0].append({"c": {"num": 1, "den": 1}, "e": [0, 0, 0, 1]})
    bad = {"feedback_lin_forgot_term": forgot, "feedback_lin_gain_changed": changed,
           "feedback_lin_coordinate_uses_v": uses_v}
    results = check([good] + list(bad.values()))
    print("z = (x0, x1, −x0 − x0³ + x2), u = x2 + x1 + 3 x0² x1 + v:  z' = A z + B v exactly;")
    print("with v = −8 z0 − 12 z1 − 6 z2, z decays exponentially")
    names = ["feedback_lin_arm"] + [f"(should fail) {k}" for k in bad]
    ok_all = True
    print()
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in [("valid_feedback_lin_arm", good)] + \
                [(f"invalid_{k}", c) for k, c in bad.items()]:
            (out / f"{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
