#!/usr/bin/env python3
"""Certify three claims about a cargo ship. All data are invented.

1. **Trim**: loading 200 t at 40 m forward of the centre of flotation, unloading 150 t at 30 m
   aft and loading 80 t at 5 m forward, with MCT 450 t·m/cm, changes the trim by at most 30 cm.
2. **Hull girder**: hogging (1.2 + 1.8 GN·m) and sagging (−0.8 − 2.0 GN·m), section modulus
   20 m³: the stress stays at most 175 MPa. The wave moments and the allowed stress stand for
   values taken from the rules of a classification society.
3. **Fuel**: 3000 nmi at 14 kn with the cube law (0.0025 t/h/kn³) uses at most the 1500 t on
   board (after the reserve).

Cases:
* ``trim``, ``hull``, ``voyage``: certified;
* ``trim_tight`` (tampered): 25 cm claimed: refused;
* ``hull_small_section`` (tampered): 16 m³: refused in hogging;
* ``voyage_15_knots`` (tampered): 15 kn: refused, with the fuel at a lower speed.

Usage:
    python3 ship_checks.py            # build, check, print a summary
    python3 ship_checks.py --write    # also refresh examples/certificates/

Question: Does my loading keep the trim, my hull hold the bending, my ship have fuel enough?
Topic: Ships
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, hull_girder_certificate, trim_change_certificate,
                         voyage_fuel_certificate)


def main() -> int:
    trim = trim_change_certificate(weights=[200, -150, 80], levers=[40, -30, 5], mct=450,
                                   max_change=30)
    hull = hull_girder_certificate(cases=[(1.2e9, 1.8e9), (-0.8e9, -2.0e9)], section_modulus=20,
                                   allowed_stress=175e6)
    voyage = voyage_fuel_certificate(coefficient="0.0025", speed=14, distance=3000, fuel=1500)
    good = {"trim": trim, "hull": hull, "voyage": voyage}
    bad = {}
    c = copy.deepcopy(trim)
    c["maxChange"] = {"num": 25, "den": 1}
    bad["trim_tight"] = c
    c = copy.deepcopy(hull)
    c["sectionModulus"] = {"num": 16, "den": 1}
    bad["hull_small_section"] = c
    c = copy.deepcopy(voyage)
    c["speed"] = {"num": 15, "den": 1}
    bad["voyage_15_knots"] = c
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:30s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_ship_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
