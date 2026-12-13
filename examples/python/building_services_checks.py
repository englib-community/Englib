#!/usr/bin/env python3
"""Certify two claims about a meeting room. All data are invented.

1. **Ventilation**: a room of 300 m³ for 25 people, needing 2 air changes per hour and 30 m³/h
   per person (rates standing for those of the code that applies), gets 800 m³/h of fresh air.
2. **Exits**: 2.4 m of exit width at 5 mm per person (a value standing for the code that
   applies) serves the 250 occupants.

Cases:
* ``ventilation``, ``exits``: certified;
* ``ventilation_crowded`` (tampered): 30 people: refused (the people set the requirement);
* ``exits_crowded`` (tampered): 600 occupants: refused, with the width missing.

Usage:
    python3 building_services_checks.py            # build, check, print a summary
    python3 building_services_checks.py --write    # also refresh examples/certificates/

Question: Does my room get enough fresh air, are my exits wide enough?
Topic: Heating, buildings and comfort
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, egress_width_certificate,
                         ventilation_flow_certificate)


def main() -> int:
    ventilation = ventilation_flow_certificate(air_changes=2, volume=300, per_person=30, people=25,
                                               flow=800)
    exits = egress_width_certificate(width="2.4", per_person="0.005", occupants=250)
    good = {"ventilation": ventilation, "exits": exits}
    bad = {}
    c = copy.deepcopy(ventilation)
    c["people"] = {"num": 30, "den": 1}
    bad["ventilation_crowded"] = c
    c = copy.deepcopy(exits)
    c["occupants"] = {"num": 600, "den": 1}
    bad["exits_crowded"] = c
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:34s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_building_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
