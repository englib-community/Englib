#!/usr/bin/env python3
"""Does a part survive an irregular load that repeats, whatever the exact stress per unit of load?

**A bracket, by hand.** The stress goes 0, 100, 20, 80, 0 MPa, a million times. The rainflow count
finds a small cycle inside a large one: 20 to 80 (range 60) and 0 to 100 (range 100). The curve of
the detail gives the life 2·10¹² / S³ at the stress range S. The damage of one history is
(100³ + 60³) / 2·10¹² = 1 216 000 / 2·10¹², so a million of them give 0.608. The stress is only
known within 10 %; 10 % more stress gives 1.1³ · 0.608 = 0.809, still below 1: accepted for every
stress in between. With 20 % the damage would be 1.2³ · 0.608 = 1.051: refused.

**A towing hitch.** A record of 1200 forces (invented: a slow swing, a faster one and bumps, in kN),
at a place where 1 kN gives 42 to 48 MPa. The curve is given by points, for the stress amplitude,
and the mean stress is corrected with the Goodman line for a strength of 520 MPa. Results:

* accepted: 2000 repeats;
* refused: 20 000 repeats, with how many would pass;
* refused: a curve that ends below the largest cycle: nothing is assumed beyond its points.

Miner's rule, the curve and the limit are models and choices of the engineer, not proved. All
data are invented.

Usage:
    python3 fatigue_history.py            # build, check, print a summary
    python3 fatigue_history.py --write    # also refresh examples/certificates/

Question: Does my part survive an irregular load that repeats?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import json
import math
import random
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, fatigue_history_certificate, fatigue_history_damage,
                         rainflow_cycles)

BRACKET = [0, 100, 20, 80, 0]                                   # MPa
DETAIL = {"stress": "range", "constant": 2 * 10 ** 12, "slope": 3, "range": [40, 400]}
STEEL = {"stress": "amplitude",                                 # MPa, cycles to failure
         "points": [[30, 100_000_000], [60, 5_000_000], [100, 500_000], [160, 60_000],
                    [250, 8_000]]}
STRENGTH = 520                                                  # MPa
PER_KN = (42, 48)                                               # MPa for 1 kN


def record(n=1200):
    """The forces of the hitch, in kN with two decimals."""
    rng = random.Random(7)
    return [F(round(100 * (2.2 + 1.6 * math.sin(k / 37) + 0.7 * math.sin(k / 4.3) +
                           rng.gauss(0, 0.35))), 100) for k in range(n)]


FORCES = record()


def bracket(scale):
    return fatigue_history_certificate(BRACKET, DETAIL, limit=1, repeats=10 ** 6, scale=scale,
                                       unit="MPa", name="bracket")


def hitch(repeats, curve=STEEL):
    return fatigue_history_certificate(FORCES, curve, limit=1, repeats=repeats, scale=PER_KN,
                                       strength=STRENGTH, unit="MPa", name="towing hitch")


GOOD = {"bracket": bracket((F(9, 10), F(11, 10))), "hitch": hitch(2000)}
BAD = {"bracket_20_percent": bracket((F(4, 5), F(6, 5))), "hitch_20000": hitch(20_000),
       "hitch_short_curve": hitch(2000, {**STEEL, "points": STEEL["points"][:4]})}


def main() -> int:
    full, half = rainflow_cycles(BRACKET, repeating=True)
    print(f"bracket: full cycles {full}, half cycles {half}")
    for s in PER_KN:
        d = fatigue_history_damage(FORCES, STEEL, repeats=2000, scale=s, strength=STRENGTH)
        print(f"hitch, 2000 repeats, {s} MPa/kN: damage {d:.4f} (floating point)")
    results = check(list(GOOD.values()) + list(BAD.values()))
    ok_all = True
    for name, res in zip(list(GOOD) + [f"(refused) {k}" for k in BAD], results):
        print(f"{name:32s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(refused)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_fatigue_history_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
