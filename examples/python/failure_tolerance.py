#!/usr/bin/env python3
"""How many cable or substation failures can a hospital's power supply survive?

An invented distribution network: a substation feeds three feeders (A, B, C); A and B join at
a ring main unit D, which feeds the hospital through two parallel cables; C feeds a separate
switchboard. The certificate claims the exact tolerance, with routes sharing nothing and a cut:

* cables: any 2 failed cables leave a route (3 routes share no cable), and losing the 3
  cables out of the substation cuts it;
* equipment: any 1 failed unit leaves a route (2 routes share no unit), and losing C and D
  cuts it, however many cables there are.

Usage:
    python3 failure_tolerance.py            # build, check, print a summary
    python3 failure_tolerance.py --write    # also refresh examples/certificates/

Topic: Electrical power and wiring
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, failure_tolerance_certificate

PARTS = ["substation", "A", "B", "C", "D", "switchboard", "hospital"]
LINKS = [("substation", "A"), ("substation", "B"), ("substation", "C"), ("A", "B"),
         ("A", "D"), ("B", "D"), ("C", "switchboard"), ("D", "hospital"), ("D", "hospital"),
         ("switchboard", "hospital")]


def main() -> int:
    cables = failure_tolerance_certificate(PARTS, LINKS, "substation", "hospital", of="links")
    units = failure_tolerance_certificate(PARTS, LINKS, "substation", "hospital", of="parts")
    print(f"cables: survives {cables['failures']}, cut {cables['cut']}")
    print(f"units:  survives {units['failures']}, cut {units['cut']}")
    too_many = copy.deepcopy(cables)  # claims 2 unit failures with routes that share D
    too_many.update(of="parts", failures=2, cut=None)
    short_cut = copy.deepcopy(units)  # D alone does not cut the hospital off
    short_cut["cut"] = ["D"]
    GOOD = {"failure_tolerance_cables": cables, "failure_tolerance_units": units}
    BAD = {"failure_tolerance_shared_unit": too_many, "failure_tolerance_short_cut": short_cut}
    for c in BAD.values():
        if c["cut"] is None:
            del c["cut"]
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:44s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
