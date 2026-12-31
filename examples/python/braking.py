#!/usr/bin/env python3
"""Does a car stop in time? All data are invented.

Usage:
    python3 braking.py            # build, check, print a summary
    python3 braking.py --write    # also refresh examples/certificates/

Topic: Cars
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, braking_certificate, with_validity

def car(speed=14, reaction=F(3, 2), slowing=5, distance=45):
    """About 50 km/h on a wet road (m, s)."""
    return braking_certificate(speed=speed, reaction=reaction, slowing=slowing, distance=distance)


# Friction, speed and reaction time were measured on a wet road in two tests (invented).
TESTS = [{"speed": 8, "slowing": 4, "reaction": 1}, {"speed": 25, "slowing": 6, "reaction": 2}]

GOOD = {"braking": car(), "braking_range": with_validity(car(), TESTS)}
BAD = {"braking_fast": car(speed=28), "braking_late": car(reaction=3),
       "braking_ice": car(slowing=1), "braking_sign": car(slowing=0),
       # a speed of 28 m/s was never tested: the stop is short enough, but the friction is not known
       "braking_range_outside": with_validity(car(speed=28, distance=150), TESTS),
       # the tests do not say how the reaction time was measured: the block must cover it
       "braking_range_missing": with_validity(car(), TESTS, fields=["speed", "slowing"])}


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
