#!/usr/bin/env python3
"""Do the hinges of a portal frame form before its columns, shears and foundations fail?

An invented portal frame (all data invented, not from any code; kN and m): two columns 4 m high
with fixed bases, a beam of 6 m with a node at midspan carrying 60 kN of gravity, and a lateral
load at the top of the left column whose size is not known in advance (it grows until the frame
sways). The intended mechanism has four plastic hinges: at both column bases (bending strength
200 kNm) and at both ends of the beam (150 kNm), with an overstrength factor of 1.25 (a project
choice; a real check takes it from the code that applies, cited by issuer, edition and clause).

With those four hinges the frame is statically determinate, so every other force is fixed by the
hinge moments and the loads. For each protected part, the producer finds that expression and a
free body (multipliers of the equilibrium equations) that proves it; the checker verifies the
proof and the strengths:

* the beam's shear at its left end, strength 180 kN;
* the left column's shear, strength 200 kN;
* the moment at the top of the left column, strength 200 kNm;
* the vertical and horizontal reactions of the left foundation, 300 kN and 250 kN.

A second, braced frame (also invented): pinned columns 4 m high, a beam of 6 m carrying 20 kN/m
of gravity along its span, and a pinned diagonal brace, the fuse, yielding at 500 kN in tension
and buckling at 300 kN in compression. Its protected parts are the beam's moment at midspan (a
section inside the member), the beam's axial force, the left column and the right foundation.

Usage:
    python3 frame_capacity_design.py            # build, check, print a summary
    python3 frame_capacity_design.py --write    # also refresh examples/certificates/

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, frame_capacity_certificate,
                         frame_capacity_design)

COORDS = [(0, 0), (0, 4), (3, 4), (6, 4), (6, 0)]
MEMBERS = [(0, 1), (1, 2), (2, 3), (4, 3)]  # left column, beam (two halves), right column
SUPPORTS = [(0, (1, 1, 1)), (4, (1, 1, 1))]
LOADS = [(0, 0, 0), (0, 0, 0), (0, -60, 0), (0, 0, 0), (0, 0, 0)]
PATTERNS = {"lateral": [(0, 0, 0), (1, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)]}
FUSES = [
    {"name": "left base", "member": 0, "end": "start", "strength": 200},
    {"name": "beam left", "member": 1, "end": "start", "strength": 150},
    {"name": "beam right", "member": 2, "end": "end", "strength": 150},
    {"name": "right base", "member": 3, "end": "start", "strength": 200},
]
PARTS = [
    {"name": "beam shear", "demand": [(("member", 1, "fy"), 1)], "strength": 180},
    {"name": "left column shear", "demand": [(("member", 0, "fx"), 1)], "strength": 200},
    {"name": "left column top", "demand": [(("member", 0, "me"), 1)], "strength": 200},
    {"name": "left foundation vertical", "demand": [(("node", 0, 1), 1)], "strength": 300},
    {"name": "left foundation horizontal", "demand": [(("node", 0, 0), 1)], "strength": 250},
]
OVERSTRENGTH = "5/4"

B_COORDS = [(0, 0), (0, 4), (6, 4), (6, 0)]
B_MEMBERS = [(0, 1), (1, 2), (3, 2), (0, 2)]  # left column, beam, right column, brace
B_PINNED = [0, 2, 3]
B_SUPPORTS = [(0, (1, 1, 0)), (3, (1, 1, 0))]
B_LOADS = [(0, 0, 0)] * 4
B_SPANS = [(1, -20, 0)]  # 20 kN/m down along the beam (to the right of its way from 1 to 2)
B_PATTERNS = {"lateral": [(0, 0, 0), (1, 0, 0), (0, 0, 0), (0, 0, 0)]}
B_FUSES = [{"name": "brace", "member": 3, "end": "axial", "strength": 500, "reverse": 300}]
B_PARTS = [
    {"name": "beam midspan", "demand": [(("member", 1, "me", "1/2"), 1)], "strength": 120},
    {"name": "beam axial", "demand": [(("member", 1, "fx"), 1)], "strength": 600},
    {"name": "left column", "demand": [(("member", 0, "fy"), 1)], "strength": 600},
    {"name": "right foundation vertical", "demand": [(("node", 3, 1), 1)], "strength": 450},
]


def main() -> int:
    for s in frame_capacity_design(COORDS, MEMBERS, SUPPORTS, LOADS, FUSES, PARTS, PATTERNS):
        expr = " + ".join(f"{a} {nm}" for nm, a in s["fuses"]) or "0"
        print(f"{s['name']:28s} = {expr} + {s['other']}")
    good = frame_capacity_certificate(COORDS, MEMBERS, SUPPORTS, LOADS, FUSES, PARTS,
                                      OVERSTRENGTH, PATTERNS)
    weak = copy.deepcopy(good)  # a column top weaker than the beam hinge it must outlast
    weak["parts"][2]["strength"] = 180
    wrong = copy.deepcopy(good)  # a free body that does not prove the beam's shear
    wrong["parts"][0]["freeBody"]["members"] = []
    braced = frame_capacity_certificate(B_COORDS, B_MEMBERS, B_SUPPORTS, B_LOADS, B_FUSES,
                                        B_PARTS, OVERSTRENGTH, B_PATTERNS, span_loads=B_SPANS,
                                        pinned=B_PINNED)
    footing = copy.deepcopy(braced)  # a foundation sized for the brace's nominal strength
    footing["parts"][3]["strength"] = "400"
    GOOD = {"frame_capacity_design_portal": good, "frame_capacity_design_braced": braced}
    BAD = {"frame_capacity_design_column_top": weak, "frame_capacity_design_free_body": wrong,
           "frame_capacity_design_braced_footing": footing}
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:45s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
