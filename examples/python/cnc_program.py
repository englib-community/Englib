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

**Drilling.** A program with canned cycles drills two holes of 8 mm, 17 mm deep, with pecks
(`G83`, 5 mm at a time), then sends the tool up to the home height (`G28`). The checker follows
the moves that the cycles stand for: the tool positions, goes down to the plane R, drills, goes
up, and goes back down into the hole it just cut.

**Arcs.** A round pocket of 30 mm: a full circle (`G3` with the end equal to the start), then a
helix that goes 2 mm deeper in one turn. The checker covers each arc with the pieces of its sweep:
a piece is a trapezoid with whole-number corners, cut in two where it is not clear. A semicircle of
radius 45 mm at the height of the clamps passes through one of them, and is refused. The controller
accepts that the radius of an arc at its end differs a little from its radius at its start; the
certificate says by how much (`arc_tolerance`).

**A rapid move across the table.** Many controllers move the axes of a rapid move at once but
along a straight line, or one after the other; some leave the path open. By default the checker
assumes the worst: any path in the box of the two ends. A diagonal rapid move at the height of the
clamps is refused for that reason, and accepted when the machine is said to move in a straight
line (`rapid="straight"`).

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


DRILLING = """\
G21 G90 G54 G99
T1 M6
M3 S8000
G83 X-20 Y0 Z-15 R2 Q5 F150
X20
G80
G91 G28 Z0
M30
"""

#: A diagonal rapid move at the height of the clamps; the clamp stands off the diagonal.
ACROSS = """\
G21 G90 G54
T1 M6
G0 X150 Y100 Z105
G0 X350 Y300 Z105
M30
"""


ARCS = """\
G21 G90 G54
T1 M6
M3 S8000
G0 X15 Y0 Z30
G1 Z-1 F200
G3 X15 Y0 I-15 J0 F600
G3 X15 Y0 Z-3 I-15 J0
G0 Z30
M30
"""

#: A semicircle of radius 45 mm at the height of the clamps (the clamp A stands 30 to 50 mm from the
#: centre in y).
CLIPPING = """\
G21 G90 G54
T1 M6
M3 S8000
G0 X45 Y0 Z5
G1 Z0 F100
G3 X-45 Y0 I-45 J0 F300
M30
"""


def arcs(program: str = ARCS, rapid="straight") -> dict:
    """The block again, with arcs: the machine says how much the radius of an arc may differ."""
    return cnc_program_certificate(
        program, start=(0, 0, 300), offsets={"G54": OFFSET}, rapid=rapid,
        travel=((0, 0, 0), (500, 400, 300)), max_feed=3000, spindle=(1000, 12000),
        tools=[end_mill(1, 6, 30, 20, 50, "end mill 12")],
        obstacles=[box_obstacle("stock", (200, 300), (170, 230), (80, 100), stock=True),
                   box_obstacle("clamp A", (210, 290), (230, 250), (80, 110)),
                   box_obstacle("clamp B", (210, 290), (150, 170), (80, 110))],
        arc_tolerance=0.01)


def drilling() -> dict:
    """The same block, drilled; the machine has a home height and a peck clearance."""
    return cnc_program_certificate(
        DRILLING, start=(0, 0, 300), offsets={"G54": OFFSET},
        travel=((0, 0, 0), (500, 400, 300)), max_feed=3000, spindle=(1000, 12000),
        tools=[end_mill(1, 4, 40, 20, 50, "drill 8")],
        obstacles=[box_obstacle("stock", (200, 300), (170, 230), (80, 100), stock=True),
                   box_obstacle("clamp A", (210, 290), (230, 250), (80, 110)),
                   box_obstacle("clamp B", (210, 290), (150, 170), (80, 110))],
        home=(0, 0, 300), peck_clearance=1)


def across(rapid=None) -> dict:
    """A rapid move across the table, with a clamp near the corner of the box of the move."""
    return cnc_program_certificate(
        ACROSS, start=(0, 0, 300), offsets={"G54": (0, 0, 0)},
        travel=((0, 0, 0), (500, 400, 300)), max_feed=3000, spindle=(1000, 12000),
        tools=[end_mill(1, 6, 30, 20, 50)],
        obstacles=[box_obstacle("clamp C", (150, 190), (280, 320), (80, 110))], rapid=rapid)


def main() -> int:
    good = {"": certificate(), "drilling": drilling(), "straight_rapid": across("straight"),
            "arcs": arcs()}
    bad = {
        "rapid_in_stock": certificate(PROGRAM.replace("G0 Z30\nM5\n", "M5\n")),
        "feed_too_high": certificate(max_feed=500),
        "leaves_travel": certificate(PROGRAM.replace("G0 X-200 Y-190", "G0 X300 Y-190")),
    }
    bad["rapid_box"] = across()
    bad["arc_clips_clamp"] = arcs(CLIPPING, rapid=("x", "y", "z"))
    bad["arc_no_tolerance"] = certificate(PROGRAM.replace("G1 X-30\n", "G2 X-30 Y15 I-30 J0\n"))
    results = check(list(good.values()) + list(bad.values()))
    ok_all = True
    names = ["pocket", "drilling", "straight_rapid", "arcs"]
    for name, res in zip(names + list(bad), results):
        print(f"{name:16s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == (name in names)
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, cert in good.items():
            suffix = f"_{name}" if name else ""
            (out / f"valid_cnc_program{suffix}.json").write_text(json.dumps(cert, indent=1) + "\n")
        for name, cert in bad.items():
            (out / f"invalid_cnc_program_{name}.json").write_text(json.dumps(cert, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
