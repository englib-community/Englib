#!/usr/bin/env python3
"""Certify three survey claims. All data are invented.

1. **Levelling loop**: four legs (0.8, 1.2, 0.9 and 1.1 km) with steps summing to -6.5 mm
   close within 12 mm times the square root of the length in km (a coefficient standing for
   the specification of the survey).
2. **Helmert transformation**: four control points of a local grid land within 1 cm of their
   known coordinates in the national grid.
3. **Drone survey**: a camera with 3.3 µm pixels and an 8.8 mm lens at 120 m sees the ground
   with pixels of at most 5 cm.

Cases:
* ``levelling``, ``helmert``, ``drone``: certified;
* ``levelling_first_order`` (tampered): a coefficient of 3 mm: refused;
* ``helmert_blunder`` (tampered): one target moved by 5 cm: refused, naming the point;
* ``drone_150m`` (tampered): flown at 150 m: refused, with the highest height allowed.

Usage:
    python3 survey_checks.py            # build, check, print a summary
    python3 survey_checks.py --write    # also refresh examples/certificates/

Question: Does my levelling loop close, do my control points fit, are my drone pixels small
    enough?
Topic: Surveying and drawings
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, ground_sample_certificate, helmert_fit_certificate,
                         levelling_loop_certificate)

SOURCE = [(0, 0), (100, 0), (100, 100), (0, 100)]
TARGET = [("1000.504", "-250.253"), ("1100.478", "-248.495"), ("1098.733", "-148.518"),
          ("998.745", "-150.271")]


def main() -> int:
    levelling = levelling_loop_certificate(steps=["1.234", "-0.567", "2.101", "-2.7745"],
                                           lengths=["0.8", "1.2", "0.9", "1.1"],
                                           coefficient="0.012")
    helmert = helmert_fit_certificate(p="0.9998", q="0.0175", tx="1000.5", ty="-250.25",
                                      source=SOURCE, target=TARGET, tolerance="0.01")
    drone = ground_sample_certificate(height=120, pixel="0.0000033", focal_length="0.0088",
                                      max_gsd="0.05")
    good = {"levelling": levelling, "helmert": helmert, "drone": drone}
    bad = {}
    c = copy.deepcopy(levelling)
    c["coefficient"] = {"num": 3, "den": 1000}
    bad["levelling_first_order"] = c
    c = copy.deepcopy(helmert)
    c["targetX"][2] = {"num": 1098783, "den": 1000}
    bad["helmert_blunder"] = c
    c = copy.deepcopy(drone)
    c["height"] = {"num": 150, "den": 1}
    bad["drone_150m"] = c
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
                (out / f"{prefix}_survey_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
