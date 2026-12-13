#!/usr/bin/env python3
"""A protection system with 2-out-of-3 voting: three pressure sensors watch a vessel, and the
system acts when at least 2 of them see high pressure. It fails to act if at least 2 of the 3
sensors fail, or if both of its two relief valves fail. Is a failure to act on demand less
likely than 1 in 50,000? All probabilities are invented.

The valid certificate assumes independent failures. The invalid one assumes nothing about
dependence (a common cause, such as a blocked shared tap, could fail all three sensors): the
bound then grows past the limit.

Usage:
    python3 fault_tree_voting.py            # build, check, print a summary
    python3 fault_tree_voting.py --write    # also refresh examples/certificates/

Topic: Reliability, risk and quality
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, all_of, any_of, at_least, check, event,
                         fault_tree_certificate)

# Probability of failing on demand: a low and a high value for each basic event.
EVENTS = [("sensor 1", F(1, 1000), F(2, 1000)),
          ("sensor 2", F(1, 1000), F(2, 1000)),
          ("sensor 3", F(1, 1000), F(2, 1000)),
          ("relief valve A", F(5, 10000), F(1, 1000)),
          ("relief valve B", F(5, 10000), F(1, 1000))]
TOP = any_of(at_least(2, event(0), event(1), event(2)), all_of(event(3), event(4)))
LIMIT = F(1, 50000)

GOOD = {"fault_tree_voting": fault_tree_certificate(events=EVENTS, top=TOP, limit=LIMIT)}
BAD = {"fault_tree_voting_dependent": fault_tree_certificate(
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
