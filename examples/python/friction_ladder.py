#!/usr/bin/env python3
"""Does a ladder slide when a person climbs it, wherever they stand? Solved by hand and by a
certificate, on both sides of the limit. All data are invented.

A ladder of 5 m leans on a smooth wall: its foot is at 3 m from the wall, its top at 4 m. It weighs
200 N, at its middle. A person of 800 N climbs it.

By hand: the wall pushes with N at a height of 4 m, and the floor holds the foot with the same
force. Moments about the foot, for a person at the top: 4 N = 200 × 1.5 + 800 × 3, so N = 675 N.
The floor carries 1000 N, so the friction coefficient must be at least 675 / 1000 = 0.675. With the
ladder alone, N = 75 N on 200 N: 0.375.

The certificate checks three cases: the ladder alone, the person at the foot and at the top. The
loads that friction can hold form a convex cone, so this covers the person at every height, and
every lighter person.

Usage:
    python3 friction_ladder.py            # build, check, print a summary
    python3 friction_ladder.py --write    # also refresh examples/certificates/

Needs NumPy and SciPy (the linear program).

Topic: Machines and mechanical parts
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, Contact, check, friction_contact_certificate,
                         friction_limits)

FOOT, TOP = (3, 0), (0, 4)
WEIGHT = ("ladder", (1.5, 2), (0, -200))
PERSON = 800


def ladder(mu, wall=0):
    """The ladder with the friction coefficient ``mu`` at the floor, and ``wall`` at the wall."""
    contacts = [Contact("floor", "ladder", normal=(0, 1), friction=mu, points=[FOOT]),
                Contact("wall", "ladder", normal=(1, 0), friction=wall, points=[TOP])]
    cases = {"ladder alone": [WEIGHT],
             "person at the foot": [WEIGHT, ("ladder", FOOT, (0, -PERSON))],
             "person at the top": [WEIGHT, ("ladder", TOP, (0, -PERSON))]}
    return friction_contact_certificate(["ladder"], contacts, cases)


def main() -> int:
    good, slides = ladder(0.675), ladder(0.67)
    pulls = copy.deepcopy(good)
    pulls["cases"][0]["forces"][1][0] = [-75, 0]            # the wall would have to pull
    slippery = copy.deepcopy(good)
    slippery["contacts"][0]["friction"] = 0.67              # the same forces, less friction
    still = copy.deepcopy(slides)
    still["cases"][0]["motion"] = [[0, 0, 0]]               # no motion shows nothing
    GOOD = {"friction_contact_ladder": good, "friction_contact_ladder_slides": slides}
    BAD = {"friction_contact_pulls": pulls, "friction_contact_slippery": slippery,
           "friction_contact_no_motion": still}
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = [r.verdict for r in results[:2]] == ["can-balance", "cannot-balance"]
    for name, res in zip(names, results):
        print(f"{name:42s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    low, high, _, _ = friction_limits(ladder, 0, 1)
    print(f"\nleast friction at the floor: between {float(low):.4f} and {float(high):.4f}"
          " (by hand 0.675)")
    low, high, _, _ = friction_limits(lambda mu: ladder(mu, mu), 0, 1)
    print(f"with the same friction at the wall: between {float(low):.4f} and {float(high):.4f}")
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
