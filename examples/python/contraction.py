#!/usr/bin/env python3
"""Certify that a system forgets where it started: any two motions approach each other.

A mass on a spring with a damper, sampled every ``STEP`` seconds, is pushed by an outside force
``d[k]`` and braked by an amplifier that saturates: ``u = −sat(GAIN · x)``. A saturation has
slopes between 0 and 1. The certificate (``dlti-contraction``) proves that any two motions
under the same force approach each other exponentially, ``V(x[k] − y[k]) ≤ ρᵏ V(x[0] − y[0])``,
for **every** amplifier whose slopes stay in ``[0, 1]``, whatever the force. So after a while
the motion depends only on the force, not on the starting state: under a periodic force, every
motion approaches the same periodic motion.

The example also simulates two motions under the same periodic force from different starts,
exactly, and prints how far apart they end.

Cases:
* ``damper``: certified;
* ``damper_faster`` (tampered): a faster rate ``ρ`` claimed with the same ``P``: refused;
* ``damper_wider_slopes`` (tampered): slopes up to 40 claimed for the amplifier: refused.

Usage:
    python3 contraction.py            # build, check, print a summary
    python3 contraction.py --write    # also refresh examples/certificates/

Question: Does a system with a saturating actuator forget its starting state?
Topic: Control
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, contraction_certificate

STEP = F(1, 10)                  # s
SPRING = F(4)                    # N/m per kg
DAMPING = F(1, 5)                # N·s/m per kg
GAIN = [F(0), F(2)]              # the amplifier brakes the speed
SATURATION = F(1, 10)            # N per kg, for the simulation only
FORCE = [F(1, 20), F(0), F(-1, 20), F(0)]   # a periodic push (N per kg), repeated
STARTS = ([F(1), F(0)], [F(-1, 2), F(1)])   # two starting states (m, m/s)
SIM_STEPS = 300
WIDE = 40                        # tampering: a slope bound the loop cannot take


def rat(x: F) -> dict:
    """A fraction as the certificate writes it."""
    return {"num": x.numerator, "den": x.denominator}


def damper():
    """Semi-implicit Euler of ``ẍ = −k x − c ẋ + u``; returns ``A`` and the input column."""
    h, k, c = STEP, SPRING, DAMPING
    return [[1 - h * h * k, h - h * h * c], [-h * k, 1 - h * c]], [[h * h], [h]]


def simulate(x):
    """Exact motion from ``x`` under the periodic force, with a saturating amplifier."""
    A, Bu = damper()
    sat = lambda v: max(-SATURATION, min(SATURATION, v))
    for k in range(SIM_STEPS):
        u = -sat(sum(g * xi for g, xi in zip(GAIN, x))) + FORCE[k % len(FORCE)]
        x = [sum(A[i][j] * x[j] for j in range(2)) + Bu[i][0] * u for i in range(2)]
    return x


def main() -> int:
    A, Bu = damper()
    good = {"damper": contraction_certificate(A, [[-b[0]] for b in Bu], [GAIN], [(0, 1)])}
    x, y = (simulate(s) for s in STARTS)
    gap = max(abs(float(a - b)) for a, b in zip(x, y))
    print(f"two motions from different starts, after {SIM_STEPS} steps: {gap:.2e} apart")
    bad = {}
    c = copy.deepcopy(good["damper"])
    rho = F(c["rho"]["num"], c["rho"]["den"])
    c["rho"] = rat(rho * rho)
    bad["faster"] = c
    c = copy.deepcopy(good["damper"])
    c["b"] = [rat(F(WIDE))]
    bad["wider_slopes"] = c
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) damper_{k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:32s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in good.items():
            (out / f"valid_contraction_{name}.json").write_text(json.dumps(c) + "\n")
        for name, c in bad.items():
            (out / f"invalid_contraction_damper_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
