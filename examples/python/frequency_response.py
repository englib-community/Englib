#!/usr/bin/env python3
"""Keep the vibrations of a machine within limits at every speed, not only at the speeds tried.

**A mass on a spring, by hand.** A mass of 2 kg stands on a spring of 100 N/m with a damper of
4 N s/m. A force of 2.8 N shakes it at the circular frequency ω. Its amplitude is

    A = 2.8 / √((100 − 2 ω²)² + 16 ω²).

With u = ω², the sum under the root is 4 u² − 384 u + 10000. It is smallest at u = 48, where it is
784 = 28². So the peak is A = 2.8 / 28 = 0.1 m exactly, at ω = √48 = 6.93 rad/s. The checker
accepts the limit 0.101 m for every ω from 0 to 20 rad/s, and refuses 0.099 m.

**A pump on its mounts.** A pump (1200 kg) stands on two rubber mounts, on a floor (6000 kg) that
bends. A small box with instruments (4 kg) sits on a bracket at one end. Bracket and box have very
little damping (0.5 % of critical). The pump runs at any speed from 600 to 3000 rpm, with an
unbalance of 0.02 kg m. The box takes 60 m/s².

Speeds tried in steps of 1 Hz give at most 48.9 m/s²: all seems well. But at 31.2 Hz the box
reaches 80 m/s², between two of these speeds. The checker finds this speed. With a box that takes
90 m/s² it proves the limit for every speed, and for every stiffness of the two mounts within 10 %.

Usage:
    python3 frequency_response.py            # build, check, print a summary
    python3 frequency_response.py --write    # also refresh examples/certificates/

Question: Do the vibrations of a pump stay within limits at every speed, not only at those tried?
Topic: Vibration
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (
    ENGLIB_HOME,
    check,
    frequency_response_certificate,
    response_amplitude,
)

# --- A mass on a spring ---------------------------------------------------------------------------

MASS = {"M": [[2]], "C": [[4]], "K": [[100]]}
PUSH = {"name": "push", "force": [2.8]}


def mass_on_spring(limit) -> dict:
    """The mass on a spring, with the amplitude at most ``limit`` (m) from 0 to 20 rad/s."""
    return frequency_response_certificate(
        **MASS, band=(0, 20), unit="rad/s", loads=[PUSH],
        outputs=[{"name": "displacement", "displacement": [1], "limit": limit}], samples=11)


# --- A pump on its mounts -------------------------------------------------------------------------

N = 4                                  # floor, pump (up and down), pump (rocking), box
FLOOR, LEFT, RIGHT = [1, 0, 0, 0], [-1, 1, -0.6, 0], [-1, 1, 0.5, 0]
BRACKET = [0, -1, -0.8, 1]             # stretch of the bracket, 0.8 m from the middle


def springs(*items) -> list[list[float]]:
    """The matrix of springs (or dampers): ``k v vᵀ`` for each ``(k, v)``, ``v`` its stretch."""
    from fractions import Fraction
    exact = [(Fraction(str(k)), [Fraction(str(x)) for x in v]) for k, v in items]
    return [[sum(k * v[i] * v[j] for k, v in exact) for j in range(N)] for i in range(N)]


M = [[6000, 0, 0, 0], [0, 1200, 0, 0], [0, 0, 300, 0], [0, 0, 0, 4]]
C = springs((20000, FLOOR), (6000, LEFT), (6000, RIGHT), (8, BRACKET))
K_REST = springs((3e7, FLOOR), (152000, BRACKET))          # without the mounts
UNBALANCE = {"name": "unbalance", "acceleration": [0, -0.02, -0.002, 0]}      # mass × radius [kg m]
BOX = {"name": "box", "acceleration": [0, 0, 0, 1]}                          # [m/s²]
FLOOR_SPEED = {"name": "floor", "velocity": [1, 0, 0, 0], "limit": 0.002}    # [m/s]


def pump(box_limit, mounts=(1_500_000, 1_500_000), samples: int = 41) -> dict:
    """The pump with each mount between two stiffnesses (N/m) and the box at most ``box_limit``."""
    lo, hi = mounts
    return frequency_response_certificate(
        M, C, K_REST, band=(600, 3000), unit="rpm", loads=[UNBALANCE],
        outputs=[{**BOX, "limit": box_limit}, FLOOR_SPEED],
        uncertain=[{"name": "left mount", "lo": lo, "hi": hi, "K": springs((1, LEFT))},
                   {"name": "right mount", "lo": lo, "hi": hi, "K": springs((1, RIGHT))}],
        samples=samples)


def main() -> int:
    k = springs((3e7, FLOOR), (152000, BRACKET), (1_500_000, LEFT), (1_500_000, RIGHT))
    curve = {f: response_amplitude(M, C, k, UNBALANCE, BOX, f) for f in range(10, 51)}
    top = max(curve, key=curve.get)
    print(f"box, speeds tried every 1 Hz: at most {curve[top]:.1f} m/s², at {top} Hz")
    good = {"mass_on_spring": mass_on_spring(0.101),
            "pump_any_mounts": pump(90, (1_350_000, 1_650_000))}
    bad = {"mass_on_spring_limit": mass_on_spring(0.099), "pump_hidden_peak": pump(60)}
    wrong = pump(90)
    wrong["C"][3][3] = -8                                   # a damper that gives energy
    bad["pump_negative_damping"] = wrong
    results = check(list(good.values()) + list(bad.values()))
    ok_all = curve[top] < 60
    for name, res in zip(list(good) + list(bad), results):
        print(f"{name:24s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == (name in good)
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                path = out / f"{prefix}_frequency_response_{name}.json"
                path.write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
