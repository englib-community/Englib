#!/usr/bin/env python3
"""Certify that a gearbox shaft is strong enough at every section, everywhere in the section.

A shaft between two bearings 300 mm apart carries a gear in the middle, which pushes it
sideways with ``GEAR_FORCE``, and passes the ``TORQUE`` of a motor to a coupling at its end. The
bending moment is largest under the gear (``F L / 4`` for a shaft simply supported at its
bearings); the torque is the same from the gear to the coupling. Three sections are checked: the
gear seat, the shoulder next to a bearing, and the coupling end, which is hollow for a cable.

The certificate (``shaft-strength``) proves that the von Mises stress from bending, torsion and
axial force stays within the allowed stress at **every point** of each section. The allowed
stress is the yield stress of the steel chosen for this example, divided by a factor of 2
chosen for this example; the certificate does not say what it should be, and it does not cover
stress concentrations, fatigue or deflection.

Cases:
* ``gearbox``: certified;
* ``gearbox_thin_gear_seat`` (tampered): a gear seat of 25 mm: refused, with the diameter that
  would pass.

Usage:
    python3 shaft_strength.py            # build, check, print a summary
    python3 shaft_strength.py --write    # also refresh examples/certificates/

Question: Is my shaft strong enough under bending and torsion together?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, shaft_strength_certificate

SPAN = 300                 # mm between the bearings
GEAR_FORCE = 4000          # N, sideways, at the middle
TORQUE = 250_000           # N·mm
TO_SHOULDER = 50           # mm from the bearing to the shoulder
YIELD = 355                # MPa, the steel chosen for this example
FACTOR = 2                 # chosen for this example
THIN = 25                  # mm, tampering: a gear seat too thin


def sections():
    """The three sections, with the moments of a shaft simply supported at its bearings."""
    reaction = F(GEAR_FORCE, 2)
    return [
        {"name": "gear seat", "outer": 40, "bending": reaction * SPAN / 2, "torque": TORQUE},
        {"name": "shoulder", "outer": 35, "bending": reaction * TO_SHOULDER, "torque": TORQUE},
        {"name": "coupling end", "outer": 32, "inner": 10, "bending": 0, "torque": TORQUE},
    ]


def main() -> int:
    allowed = F(YIELD, FACTOR)
    good = {"gearbox": shaft_strength_certificate(sections(), allowed=allowed)}
    bad = {}
    c = copy.deepcopy(good["gearbox"])
    c["sections"][0]["outer"] = {"num": THIN, "den": 1}
    bad["thin_gear_seat"] = c
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) gearbox_{k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:34s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in good.items():
            (out / f"valid_shaft_strength_{name}.json").write_text(json.dumps(c) + "\n")
        for name, c in bad.items():
            (out / f"invalid_shaft_strength_gearbox_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
