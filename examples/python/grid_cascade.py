#!/usr/bin/env python3
"""Does a blackout stop after one line is lost, and how much load is shed?

An invented six-bus grid (DC model, power in MW, all data invented): a main station (the slack
bus 0), two towns (1, 2), a small plant (3) and two villages (4, 5), on eight lines with thermal
limits. For each single line lost, the cascade is followed exactly: the power flow is solved,
every line over its limit trips, and again until no line is over its limit; an island cut off
from the main station is balanced by shedding load or cutting generation in proportion.

* Losing line 3 (town 1 to the plant): no other line trips.
* Losing line 7 (plant to village 5): lines 5 and 4 trip in turn, the plant and the villages
  form an island, and the cascade stops with 70 MW of load shed there.

The certificates claim that each cascade stops, with the slack's injection within its range and
the load shed within a bound. The trip rule (a line over its limit trips) stands for the
protection settings, which a real check takes from the grid's records.

Usage:
    python3 grid_cascade.py            # build, check, print a summary
    python3 grid_cascade.py --write    # also refresh examples/certificates/

Topic: Electrical power and wiring
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, grid_cascade, grid_cascade_certificate

LINES = [(0, 1, 10, 120), (0, 2, 10, 120), (1, 2, 5, 60), (1, 3, 8, 70), (2, 4, 8, 60),
         (3, 4, 5, 40), (4, 5, 6, 50), (3, 5, 6, 50)]  # (from, to, susceptance, limit MW)
INJECTIONS = [0, -80, -70, 60, -40, -30]  # MW: generation minus load; bus 0 is the slack


def main() -> int:
    for k in range(len(LINES)):
        stages, shed = grid_cascade(LINES, 0, INJECTIONS, [k])
        print(f"line {k} lost: lines out {stages[-1]['out']}, {float(shed):g} MW shed")
    quiet = grid_cascade_certificate(LINES, 0, INJECTIONS, [3], slack_range=(0, 300),
                                     max_shed=0)
    spread = grid_cascade_certificate(LINES, 0, INJECTIONS, [7], slack_range=(0, 300),
                                      max_shed=70)
    short = copy.deepcopy(spread)  # stops the story before the last trip
    short["stages"] = short["stages"][:2]
    optimistic = copy.deepcopy(spread)  # claims less load shed than the cascade needs
    optimistic["maxShed"] = {"num": 50, "den": 1}
    GOOD = {"grid_cascade_no_trip": quiet, "grid_cascade_island": spread}
    BAD = {"grid_cascade_not_stopped": short, "grid_cascade_shed": optimistic}
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
