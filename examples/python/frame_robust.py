#!/usr/bin/env python3
"""Does a building frame stay up if a column is lost, and does it yield before it breaks?

Two invented plane frames (kN and m, all data invented):

* a one-storey frame of two bays, 6 m each, on three fixed columns 4 m high, carrying an
  accidental load combination. It must stand without each column in turn (alternate load
  paths): one static state per removal scenario, so by the static theorem no mechanism of the
  damaged frame collapses;
* a two-storey frame of one bay whose members yield in bending before their shear strength is
  reached, with an overstrength factor of 1.25, and whose columns are 1.3 times stronger than the
  beams at each floor joint (capacity design). The factor and the ratio are placeholders: a
  real check takes them from the design code that applies, cited.

Usage:
    python3 frame_robust.py            # build, check, print a summary
    python3 frame_robust.py --write    # also refresh examples/certificates/

Needs NumPy and SciPy (the linear programs).

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, PlasticMember, check, frame_ductile_certificate,
                         frame_removal_certificate)

# One storey, two bays: bases 0, 3, 6; column tops 1, 4, 7; mid-span nodes 2 and 5.
COORDS = [(0, 0), (0, 4), (3, 4), (0 + 6, 0), (6, 4), (9, 4), (12, 0), (12, 4)]
COLUMN = dict(axial=F(1500), shear=F(400), bending=F(150))
BEAM = dict(axial=F(1500), shear=F(500), bending=F(320))
MEMBERS = [PlasticMember(0, 1, **COLUMN), PlasticMember(3, 4, **COLUMN),
           PlasticMember(6, 7, **COLUMN), PlasticMember(1, 2, **BEAM),
           PlasticMember(2, 4, **BEAM), PlasticMember(4, 5, **BEAM), PlasticMember(5, 7, **BEAM)]
SUPPORTS = {0: (True, True, True), 3: (True, True, True), 6: (True, True, True)}
LOADS = {1: (0, -20, 0), 2: (0, -40, 0), 4: (0, -20, 0), 5: (0, -40, 0), 7: (0, -20, 0)}
SCENARIOS = [("intact", [], LOADS), ("without the left column", [0], LOADS),
             ("without the middle column", [1], LOADS), ("without the right column", [2], LOADS)]

# Two storeys, one bay: columns 0-1, 1-2 and 3-4, 4-5; beams 1-4 and 2-5.
COORDS2 = [(0, 0), (0, F(7, 2)), (0, 7), (6, 0), (6, F(7, 2)), (6, 7)]
COL2 = dict(axial=F(2000), shear=F(250), bending=F(250))
BEAM2 = dict(axial=F(1500), shear=F(200), bending=F(180))
MEMBERS2 = [PlasticMember(0, 1, **COL2), PlasticMember(1, 2, **COL2), PlasticMember(3, 4, **COL2),
            PlasticMember(4, 5, **COL2), PlasticMember(1, 4, **BEAM2),
            PlasticMember(2, 5, **BEAM2)]
JOINTS = [(1, [0, 1], [4], F(13, 10)), (4, [2, 3], [4], F(13, 10))]


def main() -> int:
    removal = frame_removal_certificate(COORDS, MEMBERS, SUPPORTS, SCENARIOS)
    ductile = frame_ductile_certificate(COORDS2, MEMBERS2, F(5, 4), JOINTS)
    carried = copy.deepcopy(removal)  # the middle column is removed but still carries force
    carried["scenarios"][2]["forces"][1] = copy.deepcopy(removal["scenarios"][0]["forces"][1])
    intact_forces = copy.deepcopy(removal)  # the intact forces used without the left column
    intact_forces["scenarios"][1]["forces"] = copy.deepcopy(removal["scenarios"][0]["forces"])
    left = removal["scenarios"][1]["forces"][0]
    intact_forces["scenarios"][1]["forces"][0] = copy.deepcopy(left)
    strong_beams = frame_ductile_certificate(
        COORDS2, MEMBERS2[:4] + [PlasticMember(1, 4, axial=F(1500), shear=F(400),
                                               bending=F(400)), MEMBERS2[5]], F(5, 4), JOINTS)
    weak_shear = frame_ductile_certificate(
        COORDS2, MEMBERS2[:5] + [PlasticMember(2, 5, axial=F(1500), shear=F(60),
                                               bending=F(180))], F(5, 4), JOINTS)
    GOOD = {"frame_removal_two_bays": removal, "frame_ductile_two_storeys": ductile}
    BAD = {"frame_removal_still_carried": carried, "frame_removal_intact_forces": intact_forces,
           "frame_ductile_strong_beams": strong_beams, "frame_ductile_weak_shear": weak_shear}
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
