#!/usr/bin/env python3
"""How far can a position servo lag its planned motion?

The motor of ``lqr_servo.py`` (angle and speed, sampled every 10 ms) follows a planned motion
``r`` of its model with the feedforward command that produces it, plus a correction
``F (x − r)`` from the error. The real axis also feels a load torque, and the feedforward is
not exact (friction): together they enter like a command error of at most 0.1 (in the units
of ``u``), so ``|δ|² + |d|² ≤ 0.01`` at every step.

The error ``x − r`` then follows a closed loop of its own, whatever the planned motion; the
Lean checker proves, from an invariant ellipsoid of that loop, that the **following error**
stays within its tolerance and the **correction of the command** within its bound at every
step, **for every planned motion** the model can follow (a trapezoidal move, a sine, any
other). A simulation of one trapezoidal move with random loads stays far inside the bound:
the bound holds for the worst sequence of loads, which random ones seldom approach.

Refused: a tolerance ten times tighter, loads larger than proved, and a gain changed after
the ellipsoid was computed.

The numbers are invented for the example.

Usage:
    python3 servo_tracking.py            # build, check, print a summary
    python3 servo_tracking.py --write    # also refresh examples/certificates/

Question: How far can a position servo lag its planned motion?
Topic: Control
"""

from __future__ import annotations

import json
import random
import sys
from copy import deepcopy
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, servo_certificate

A = [[1, F("0.01")], [0, F("0.98")]]
B = [[0], [F("0.1")]]
E = [[0], [F("0.1")]]                 # the load acts like a command error
GAIN = [[F("-26.07"), F("-3.402")]]   # the optimal gain of lqr_servo.py, rounded
MU = F("0.01")                        # |δ|² + |d|² ≤ 0.01: each at most about 0.07
FOLLOWING = F("0.08")                 # tolerance on the angle error (rad)
CORRECTION = F("4")                   # bound on the correction F e of the command


def simulate(seed: int = 1) -> tuple[float, float]:
    """A trapezoidal move of 2 rad (speed 4 rad/s, acceleration 40 rad/s²) with random loads
    and feedforward errors within the bound; the largest following error and correction."""
    rnd = random.Random(seed)
    a = [[float(v) for v in row] for row in A]
    b, e = [float(r[0]) for r in B], [float(r[0]) for r in E]
    f = [float(v) for v in GAIN[0]]
    r, x = [0.0, 0.0], [0.0, 0.0]
    worst_e = worst_u = 0.0
    for k in range(200):
        t = k * 0.01
        acc = 40.0 if t < 0.1 else (-40.0 if 0.5 <= t < 0.6 else 0.0)
        uff = (r[1] + 0.01 * acc - a[1][1] * r[1]) / b[1]   # the command that gives acc
        r_next = [r[0] + a[0][1] * r[1], a[1][1] * r[1] + b[1] * uff]
        ang = rnd.uniform(0, 6.283)
        size = 0.0999 * rnd.random() ** 0.2
        dff, d = size * 0.7071 * (1 if ang < 3.14 else -1), size * 0.7071 * rnd.choice((-1, 1))
        corr = f[0] * (x[0] - r[0]) + f[1] * (x[1] - r[1])
        u = uff + dff + corr
        x = [a[0][0] * x[0] + a[0][1] * x[1], a[1][1] * x[1] + b[1] * u + e[1] * d]
        r = r_next
        worst_e = max(worst_e, abs(x[0] - r[0]))
        worst_u = max(worst_u, abs(corr))
    return worst_e, worst_u


def main() -> int:
    limits = [("following error", [1, 0], FOLLOWING),
              ("command correction", GAIN[0], CORRECTION)]
    good = servo_certificate(A, B, E, GAIN, MU, limits)
    tight = deepcopy(good)
    tight["limits"][0]["b2"] = {"num": 64, "den": 1000000}     # 0.008 rad
    loads = deepcopy(good)
    loads["mu"] = {"num": 4, "den": 100}
    changed = deepcopy(good)
    changed["F"][0][0] = {"num": -20, "den": 1}
    bad = {"servo_tight": tight, "servo_loads": loads, "servo_gain_changed": changed}
    results = check([good] + list(bad.values()))
    worst_e, worst_u = simulate()
    print(f"proved: |following error| ≤ {float(FOLLOWING)} rad, |correction| ≤ "
          f"{float(CORRECTION)} at every step, for every planned motion")
    print(f"one simulated trapezoidal move: largest following error {worst_e:.4f} rad, "
          f"largest correction {worst_u:.3f}")
    names = ["servo_motor"] + [f"(should fail) {k}" for k in bad]
    ok_all = worst_e <= FOLLOWING and worst_u <= CORRECTION
    print()
    for name, res in zip(names, results):
        print(f"{name:34s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in [("valid_servo_motor", good)] + \
                [(f"invalid_{k}", c) for k, c in bad.items()]:
            (out / f"{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
