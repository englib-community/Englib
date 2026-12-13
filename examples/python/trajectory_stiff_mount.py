#!/usr/bin/env python3
"""Does a machine on a rubber mount stay within its travel while it shakes? The rubber gets much
stiffer when pressed far (the force grows with the cube of the travel). All data are invented.

Usage:
    python3 trajectory_stiff_mount.py            # build, check, print a summary
    python3 trajectory_stiff_mount.py --write    # also refresh examples/certificates/

Topic: Vibration
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, trajectory_certificate

X, V = inp(0), inp(1)
# Invented mount, per kg of machine, travel in cm: force k x + b x³.
DAMPING = F(4, 10)  # 1/s
STIFF = 1  # 1/s²
HARDENING = 4  # 1/(cm² s²)
EQUATIONS = [V, -DAMPING * V - STIFF * X - HARDENING * X * X * X]  # x' = v, v' = -c v - k x - b x³
# Pressed 1 cm, the mount is 13 times stiffer than at rest (1 + 3 b x²), so one fixed measure of
# error does not fit the whole swing. The checker finds new coordinates along the way.
SECONDS, STEPS_PER_SECOND = 6, 40


def rate(_t, y):
    return [y[1], -float(DAMPING) * y[1] - STIFF * y[0] - HARDENING * y[0] ** 3]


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


def cert(low):
    # Released from rest, pressed 1 cm. The solver's states are the path's ends.
    ts, ys = rk4(rate, 0.0, [1.0, 0.0], float(SECONDS), STEPS_PER_SECOND * SECONDS)
    return trajectory_certificate(equations=EQUATIONS, state=["travel cm", "speed cm/s"],
                                  times=ts, states=ys,
                                  start_error=F(1, 10**6), radius=F(1, 20),
                                  low=[low, None], high=[F(105, 100), None],
                                  find_coordinates=True)


# The machine swings back to about -0.77 cm: a limit of -0.8 cm holds, -0.75 cm does not.
GOOD = {"trajectory_stiff_mount": cert(F(-8, 10))}
BAD = {"trajectory_stiff_mount_tight": cert(F(-75, 100))}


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
