#!/usr/bin/env python3
"""Every joint is slow enough: is the tool? Invented data.

An arm with six joints moves over a smooth curve. Each joint stays within its limits. But the speeds
of the joints add up at the tool, and the log of the planner, with two positions per second,
shows only some moments. The certificate covers every moment.

Cases:
* ``first plan``: the joints and the tool are within their limits at all sampled times; between two
  of them the tool is too fast, and the search says when;
* ``slower``: the same path in more time: certified;
* ``weaker motors``: the slower plan with less acceleration allowed: refused.

Usage:
    python3 robot_speed.py            # build, check, print a summary
    python3 robot_speed.py --write    # also refresh examples/certificates/

Question: Does the tool of my robot stay below its speed limit all the time?
Topic: Robots
"""

from __future__ import annotations

import copy
import json
import sys

import numpy as np
from scipy.interpolate import CubicSpline

from englib_cert import (ENGLIB_HOME, RobotTooFast, check, robot_speed_certificate, spline_path,
                         tool_points)

JOINTS = ["base", "shoulder", "elbow", "forearm", "wrist", "hand"]
FRAMES = [{"name": "tool", "moves": [
    ("shift", [0, 0, 0.34]), ("hinge", "z", "base"), ("hinge", "y", "shoulder"),
    ("shift", [0, 0, 0.42]), ("hinge", "y", "elbow"), ("hinge", "z", "forearm"),
    ("shift", [0, 0, 0.40]), ("hinge", "y", "wrist"), ("hinge", "z", "hand"),
    ("shift", [0, 0, 0.18])]}]
#: the waypoints (rad); the motion starts and ends at rest
WAY = [[-1.1, 0.75, 0.75, 0, 0.6, 0], [0, 0.2, 1.3, 0, 0.9, 0.6], [1.1, 0.75, 0.75, 0, 0.6, 1.2]]
#: limits: joints (rad/s, rad/s²) and tool (m/s)
JOINT_SPEED, JOINT_ACCELERATION, TOOL_SPEED = 2.0, 3.5, 1.0
#: seconds between two positions of the log
LOG = 0.5


def plan(time):
    """The pieces and their times, when each of the two parts takes ``time``."""
    spline = CubicSpline(np.array([0, 1, 2]) * time, WAY, bc_type="clamped")
    return spline, {"pieces": spline_path(spline), "times": [time, time]}


def certificate(time):
    return robot_speed_certificate(
        joints=JOINTS, frames=FRAMES, joint_speeds=[JOINT_SPEED] * 6,
        joint_accelerations=[JOINT_ACCELERATION] * 6, **plan(time)[1],
        points=[{"name": "tool", "frame": "tool", "at": [0, 0, 0], "speed": TOOL_SPEED}])


def logged(time) -> float:
    """The largest speed of the tool as the log shows it: distance over time between two lines."""
    at = plan(time)[0](np.arange(0, 2 * time + LOG / 2, LOG))
    p = np.array(tool_points(joints=JOINTS, frames=FRAMES, poses=at.tolist(),
                             points=[{"name": "tool", "frame": "tool", "at": [0, 0, 0]}]))[:, 0]
    return float(np.linalg.norm(np.diff(p, axis=0), axis=1).max() / LOG)


def main() -> int:
    fast, slow = 1.02, 1.1
    print(f"first plan    the log shows at most {logged(fast):.3f} m/s", end=", but ")
    try:
        certificate(fast)
        found = "no limit is passed"
    except RobotTooFast as e:
        found = str(e)
    print(found)
    slower = certificate(slow)
    weaker = copy.deepcopy(slower)
    weaker["jointAccelerations"] = ["5/2"] * 6
    results = check([slower, weaker])
    for name, result in zip(("slower", "weaker motors"), results):
        print(f"{name:13} {result.summary if result.ok else 'REFUSED: ' + str(result.error)}")
    if "--write" in sys.argv:
        path = ENGLIB_HOME / "examples" / "certificates"
        for prefix, cert in (("valid", slower), ("invalid", weaker)):
            (path / f"{prefix}_robot_speed.json").write_text(json.dumps(cert, indent=1) + "\n")
    missed = logged(fast) < TOOL_SPEED and "point tool" in found
    return 0 if missed and [r.ok for r in results] == [True, False] else 1


if __name__ == "__main__":
    sys.exit(main())
