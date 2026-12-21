#!/usr/bin/env python3
"""How long do the people on an office floor need to reach safety, and is it fast enough?

An invented office floor (all data invented, not from any code): two offices with 40 and 30
people open onto a corridor; from the corridor, a stair goes down through a landing to the lobby
and the street, and an outside escape stair leads to the yard. Steps of 5 s. Each link lets in
at most a number of people per step (its width times a specific flow, invented here: a real
check takes it from the code that applies, cited by issuer, edition and clause) and takes a
number of steps to go through (from its length and a walking speed). The corridor and the
landing hold at most 30 and 20 people.

The fewest steps come from maximum flows on the time-expanded network; the certificate gives the
schedule (people entering each link at each step) and claims that everyone reaches the street or
the yard within those steps, within the time available (here 180 s, an invented figure: a real
one comes from fire models).

Usage:
    python3 evacuation.py            # build, check, print a summary
    python3 evacuation.py --write    # also refresh examples/certificates/

Topic: Reliability, risk and quality
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, evacuation, evacuation_certificate

SPACES = [
    {"name": "Office A", "people": 40, "capacity": 60},
    {"name": "Office B", "people": 30, "capacity": 50},
    {"name": "Corridor", "people": 0, "capacity": 30},
    {"name": "Landing", "people": 0, "capacity": 20},
    {"name": "Lobby", "people": 0, "capacity": 40},
    {"name": "Street", "people": 0, "exit": True},
    {"name": "Yard", "people": 0, "exit": True},
]
LINKS = [  # (from, to, people per step, steps)
    ("Office A", "Corridor", 6, 1),
    ("Office B", "Corridor", 6, 1),
    ("Corridor", "Landing", 5, 2),
    ("Landing", "Lobby", 5, 2),
    ("Lobby", "Street", 8, 1),
    ("Corridor", "Yard", 3, 4),
]
STEP = 5  # seconds
AVAILABLE = 180  # seconds


def main() -> int:
    T, flows = evacuation(SPACES, LINKS)
    print(f"everyone is safe after {T} steps ({T * STEP} s)")
    good = evacuation_certificate(SPACES, LINKS, STEP, AVAILABLE, flows)
    slow = copy.deepcopy(good)  # less time available than needed
    slow["available"] = {"num": (T - 1) * STEP, "den": 1}
    crowd = copy.deepcopy(good)  # more people through the first door than it lets in
    crowd["flows"][0][0] = {"num": 7, "den": 1}
    short = copy.deepcopy(good)  # stops one step early
    short["flows"] = short["flows"][:-1]
    GOOD = {"evacuation_office": good}
    BAD = {"evacuation_too_slow": slow, "evacuation_over_capacity": crowd,
           "evacuation_not_cleared": short}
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
