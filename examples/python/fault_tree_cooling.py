#!/usr/bin/env python3
"""Loss of cooling in a plant: is it less likely than 1 in 1,000 per year? The fault tree:
cooling is lost if both pumps fail, or the outlet valve sticks, or both the grid and the diesel
generator are lost. The checker proves the bound for every probability model that fits the
ranges. All probabilities are invented.

The valid certificate assumes independent failures. The invalid one assumes nothing about
dependence (a common cause could fail both pumps at once): the bound then grows past the limit.
That is the point of the example: redundancy helps only as much as failures are independent.

Usage:
    python3 fault_tree_cooling.py            # build, check, print a summary
    python3 fault_tree_cooling.py --write    # also refresh examples/certificates/

Topic: Reliability, risk and quality
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, all_of, any_of, check, event, fault_tree_certificate)

# Probability per year: a low and a high value for each basic event.
EVENTS = [("pump A fails", F(1, 200), F(1, 100)),
          ("pump B fails", F(1, 200), F(1, 100)),
          ("outlet valve sticks", F(1, 100000), F(2, 100000)),
          ("grid lost", F(1, 20), F(1, 10)),
          ("diesel generator fails", F(1, 1000), F(2, 1000))]
PUMP_A, PUMP_B, VALVE, GRID, DIESEL = range(5)
TOP = any_of(all_of(event(PUMP_A), event(PUMP_B)), event(VALVE),
             all_of(event(GRID), event(DIESEL)))
LIMIT = F(1, 1000)

GOOD = {"fault_tree_cooling": fault_tree_certificate(events=EVENTS, top=TOP, limit=LIMIT)}
BAD = {"fault_tree_cooling_dependent": fault_tree_certificate(
    events=EVENTS, top=TOP, limit=LIMIT, independent=False)}


def main() -> int:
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
