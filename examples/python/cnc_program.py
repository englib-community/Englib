#!/usr/bin/env python3
"""Prove that a milling program stays within the machine and clear of the clamps, at every point.

**A pocket in a block, by hand.** A block of 100 × 60 mm and 20 mm thick is held by two clamps,
20 mm beside its long sides, which rise 10 mm above its top. An end mill of 12 mm diameter (its
cutting part 30 mm long) sits in a holder of 40 mm diameter. The program goes down 3 mm into the
block, cuts a rectangle of 60 × 30 mm, goes straight up, and moves away.

* The holder is 30 mm above the tip, so at the depth of the cut its bottom is at 127 mm of the
  machine's height. The clamps end at 110 mm: the holder passes over them at every point.
* The cutting part may be in the block when it cuts, or when it goes straight up, but not when it
  moves fast sideways: a rapid move at the depth of the cut is refused, with its line.
* Nothing is checked about what is cut: only the machine's travel, the limits and the obstacles.

Usage:
    python3 cnc_program.py            # build, check, print a summary
    python3 cnc_program.py --write    # also refresh examples/certificates/

Question: Does a milling program stay within the machine and clear of the clamps?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, box_obstacle, check, cnc_program_certificate,
                         end_mill)

#: The work zero is on the top of the block, in the middle: machine (250, 200, 100).
OFFSET = (250, 200, 100)

PROGRAM = """\
(Pocket 60 x 30 x 3 in a block: work coordinates, G54)
G21 G90 G54
T1 M6
G0 X0 Y0 Z30
M3 S8000
G1 Z-3 F200
G1 X30 F600
G1 Y15
G1 X-30
G1 Y-15
G1 X30
G1 Y0
G0 Z30
M5
G0 X-200 Y-190
M30
"""


def certificate(program: str = PROGRAM, max_feed=3000) -> dict:
    """The block, its two clamps, the end mill and the machine."""
    return cnc_program_certificate(
        program, start=(0, 0, 300), offsets={"G54": OFFSET},
        travel=((0, 0, 0), (500, 400, 300)), max_feed=max_feed, spindle=(1000, 12000),
        tools=[end_mill(1, 6, 30, 20, 50, "end mill 12, in a holder of 40")],
        obstacles=[box_obstacle("stock", (200, 300), (170, 230), (80, 100), stock=True),
                   box_obstacle("clamp A", (210, 290), (230, 250), (80, 110)),
                   box_obstacle("clamp B", (210, 290), (150, 170), (80, 110))])


def main() -> int:
    good = {"": certificate()}
    bad = {
        "rapid_in_stock": certificate(PROGRAM.replace("G0 Z30\nM5\n", "M5\n")),
        "feed_too_high": certificate(max_feed=500),
        "leaves_travel": certificate(PROGRAM.replace("G0 X-200 Y-190", "G0 X300 Y-190")),
    }
    bad["arc"] = certificate(PROGRAM.replace("G1 X-30\n", "G2 X-30 Y15 I-30 J0\n"))
    results = check(list(good.values()) + list(bad.values()))
    ok_all = True
    for name, res in zip(["pocket"] + list(bad), results):
        print(f"{name:16s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == (name == "pocket")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        (out / "valid_cnc_program.json").write_text(json.dumps(good[""], indent=1) + "\n")
        for name, cert in bad.items():
            (out / f"invalid_cnc_program_{name}.json").write_text(json.dumps(cert, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
