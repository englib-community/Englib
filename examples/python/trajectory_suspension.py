#!/usr/bin/env python3
"""Does a car wheel stay within its travel after a bump? A quarter of a car: the body on its
spring and damper, the wheel on its tyre. The checker finds its own coordinates. All data are
invented.

Usage:
    python3 trajectory_suspension.py            # build, check, print a summary
    python3 trajectory_suspension.py --write    # also refresh examples/certificates/

Topic: Cars
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, trajectory_certificate

def rk4(f, t0, y0, t1, steps):
    """What a solver does: Runge-Kutta in floating point, with fixed steps."""
    h = (t1 - t0) / steps
    ts, ys = [t0], [list(y0)]
    t, y = t0, list(y0)
    for _ in range(steps):
        k1 = f(t, y)
        k2 = f(t + h / 2, [a + h / 2 * b for a, b in zip(y, k1)])
        k3 = f(t + h / 2, [a + h / 2 * b for a, b in zip(y, k2)])
        k4 = f(t + h, [a + h * b for a, b in zip(y, k3)])
        y = [a + h / 6 * (b + 2 * c + 2 * d + e) for a, b, c, d, e in zip(y, k1, k2, k3, k4)]
        t += h
        ts.append(t)
        ys.append(y)
    return ts, ys


ZB, VB, ZW, VW, T, CS = inp(0), inp(1), inp(2), inp(3), inp(4), inp(5)
# Invented quarter car: body mass 250 kg, wheel mass 40 kg, spring 16 kN/m, tyre 160 kN/m, and a
# damper between 900 and 1100 N s/m (it wears).
MB, MW, KS, KT = 250, 40, 16000, 160000
DAMPER = ("damper N s/m", 900, 1100)
# Heights from rest (m): body zb, wheel zw; speeds vb, vw.
EQUATIONS = [VB,
             (-KS * (ZB - ZW) - CS * (VB - VW)) / MB,
             VW,
             (KS * (ZB - ZW) + CS * (VB - VW) - KT * ZW) / MW]
STATE = ["body m", "body speed m/s", "wheel m", "wheel speed m/s"]
STEPS_PER_SECOND = 200  # checked steps; the solver runs twice as many, every other is a middle


def rate(t, y):
    zb, vb, zw, vw = y
    cs = (DAMPER[1] + DAMPER[2]) / 2
    return [vb, (-KS * (zb - zw) - cs * (vb - vw)) / MB, vw,
            (KS * (zb - zw) + cs * (vb - vw) - KT * zw) / MW]


def cert(start, seconds, wheel_limit):
    ts, ys = rk4(rate, 0.0, start, float(seconds), 2 * STEPS_PER_SECOND * seconds)
    return trajectory_certificate(equations=EQUATIONS, state=STATE, parameters=[DAMPER],
                                  times=ts[::2], states=ys[::2], mid_states=ys[1::2],
                                  start_error=F(1, 100000), radius=F(1, 10),
                                  low=[None, None, -wheel_limit, None],
                                  high=[None, None, wheel_limit, None],
                                  find_coordinates=True)


# The bump lifts the wheel by 4 cm and throws it up at 1 m/s. Does it stay within 6 cm of rest?
GOOD = {"trajectory_suspension": cert([0.0, 0.0, 0.04, 1.0], 2, F(6, 100))}
# Within 4 cm: no, it starts there and still moves up.
BAD = {"trajectory_suspension_tight": cert([0.0, 0.0, 0.04, 1.0], 2, F(4, 100))}


def main() -> int:
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:34s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
