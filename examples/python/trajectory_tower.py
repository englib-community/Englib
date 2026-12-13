#!/usr/bin/env python3
"""Does a water tower stay within its sway limit while its tank drains? As the water runs out the
tower gets lighter and swings faster, so the motion slowly changes: the checker finds new
coordinates again along the way. All data are invented.

Usage:
    python3 trajectory_tower.py            # build, check, print a summary
    python3 trajectory_tower.py --write    # also refresh examples/certificates/

Topic: Beams, columns, frames and trusses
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


X, V, T, C = inp(0), inp(1), inp(2), inp(3)
# Invented tower, as one mass on a spring: stiffness 80 kN/m; the mass falls from 20 t to 5 t over
# 60 s as the tank drains (250 kg/s); damping between 15 and 17 kN s/m.
K = 80000
M0, DRAIN = 20000, 250
DAMPING = ("damping N s/m", 15000, 17000)
EQUATIONS = [V, (-K * X - C * V) / (M0 - DRAIN * T)]
STATE = ["sway m", "sway speed m/s"]
STEPS_PER_SECOND = 20  # checked steps; the solver runs twice as many, every other is a middle
SECONDS = 60


def rate(t, y):
    x, v = y
    c = (DAMPING[1] + DAMPING[2]) / 2
    return [v, (-K * x - c * v) / (M0 - DRAIN * t)]


def cert(start, limit):
    ts, ys = rk4(rate, 0.0, start, float(SECONDS), 2 * STEPS_PER_SECOND * SECONDS)
    return trajectory_certificate(equations=EQUATIONS, state=STATE, parameters=[DAMPING],
                                  times=ts[::2], states=ys[::2], mid_states=ys[1::2],
                                  start_error=F(1, 100000), radius=F(1, 10),
                                  low=[-limit, None], high=[limit, None],
                                  find_coordinates=True)


# A gust leaves the tower swaying 5 cm (and moving at 10 cm/s). Does it stay within 8 cm?
GOOD = {"trajectory_tower": cert([0.05, 0.1], F(8, 100))}
# Within 5 cm: no, it starts there and still moves outwards.
BAD = {"trajectory_tower_tight": cert([0.05, 0.1], F(5, 100))}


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
