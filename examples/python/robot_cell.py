#!/usr/bin/env python3
"""Two robots and a cart share a space: what if one of them is late? Invented data.

Two arms take turns at the same place, while a cart drives past. Each plan has its own timing. On
the common clock everything stays clear. But the controllers do not start at the same instant, and a
robot is never exactly where its plan says. The certificate covers every motion that is as near to
the plan as stated.

Cases:
* ``on time``: every joint follows its plan exactly: certified;
* ``0.1 s``: each robot and the cart can be up to 0.1 s early or late: certified;
* ``0.15 s``: the two hands can come too near; the search says when.

Usage:
    python3 robot_cell.py            # build, check, print a summary
    python3 robot_cell.py --write    # also refresh examples/certificates/

Question: Can two robots share a space if one of them is late?
Topic: Robots
"""

from __future__ import annotations

import copy
import json
import math
import sys

import numpy as np
from scipy.interpolate import CubicSpline

from englib_cert import (ENGLIB_HOME, RobotTooNear, check, delay_errors, robot_at,
                         robot_clearance_certificate, same_clock, spline_path)

ARM = {"joints": ["base", "shoulder", "elbow"],
       "frames": [{"name": "upper", "moves": [("shift", [0, 0, 0.4]), ("hinge", "z", "base"),
                                              ("hinge", "y", "shoulder")]},
                  {"name": "fore", "on": "upper", "moves": [("shift", [0, 0, 0.5]),
                                                            ("hinge", "y", "elbow")]}],
       "bodies": [{"name": "column", "points": [[0, 0, 0], [0, 0, 0.3]], "radius": 0.08},
                  {"name": "upper", "frame": "upper", "points": [[0, 0, 0], [0, 0, 0.5]],
                   "radius": 0.06},
                  {"name": "hand", "frame": "fore", "points": [[0, 0, 0], [0, 0, 0.5]],
                   "radius": 0.05}]}
LEFT = robot_at(ARM, "left")
RIGHT = robot_at(ARM, "right", [("shift", [1.3, 0, 0]), ("turn", "z", math.pi)])
#: a cart that drives along y, in front of both
CART = {"name": "cart", "frame": "cart", "radius": 0.02,
        "points": [[x, y, z] for x in (-0.25, 0.25) for y in (-0.3, 0.3) for z in (0.05, 0.4)]}
#: positions (rad): over the shared place, and to the side of it
OVER, AWAY = [0, 0.7, 1.0], [1.2, 0.2, 1.2]


def motion(times, points):
    """A smooth motion through the points, at rest at both ends."""
    spline = CubicSpline(times, np.array(points, float).reshape(len(times), -1), bc_type="clamped")
    return {"pieces": spline_path(spline), "times": np.diff(times).tolist()}


PLAN = same_clock(motion([0, 1.5, 3], [OVER, AWAY, AWAY]),           # the left arm leaves
                  motion([0, 0.9, 2.4], [AWAY, AWAY, OVER]),         # the right arm comes
                  motion([0, 4], [[-2.5], [-0.9]]))                  # the cart arrives
JOINTS = [*LEFT["joints"], *RIGHT["joints"], "cart"]


def certificate(delay):
    return robot_clearance_certificate(
        joints=JOINTS, pieces=PLAN["pieces"], clearance=0.03,
        frames=[*LEFT["frames"], *RIGHT["frames"],
                {"name": "cart", "moves": [("shift", [0.65, 0, 0]), ("slide", "y", "cart")]}],
        bodies=[*LEFT["bodies"], *RIGHT["bodies"], CART],
        joint_errors=delay_errors(PLAN, delay),
        may_touch=[(f"{r} {a}", f"{r} {b}") for r in ("left", "right")
                   for a, b in (("column", "upper"), ("upper", "hand"))])


def main() -> int:
    on_time, late = certificate(0), certificate(0.1)
    try:
        certificate(0.15)
        found = "certified"
    except RobotTooNear as e:
        found = str(e)
    wrong = copy.deepcopy(late)
    wrong["jointErrors"] = [str(e) for e in delay_errors(PLAN, 0.15)]
    results = check([on_time, late, wrong])
    for name, result in zip(("on time", "0.1 s", "0.15 s"), results):
        print(f"{name:8} {result.summary if result.ok else 'REFUSED: ' + str(result.error)}")
    print(f"{'':8} {found}")
    if "--write" in sys.argv:
        path = ENGLIB_HOME / "examples" / "certificates"
        for prefix, cert in (("valid", late), ("invalid", wrong)):
            (path / f"{prefix}_robot_cell.json").write_text(json.dumps(cert, indent=1) + "\n")
    return 0 if "can be" in found and [r.ok for r in results] == [True, True, False] else 1


if __name__ == "__main__":
    sys.exit(main())
