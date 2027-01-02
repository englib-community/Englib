#!/usr/bin/env python3
"""Are the motors strong enough for the whole motion with the heavier tool? Invented data.

An arm with six joints moves a tool over a smooth curve. Each joint is strong enough to hold the arm
in the start, the middle and the end position. But during the motion gravity, the accelerations and
the turning of the other joints add up. The certificate covers every moment of the motion.

Cases:
* ``quick``: every joint holds the three positions, but in between the shoulder is too weak,
  and the search says when;
* ``slower``: the same path in more time: certified;
* ``heavier tool``: the slower plan with 2 kg more at the tool: refused.

Usage:
    python3 robot_torque.py            # build, check, print a summary
    python3 robot_torque.py --write    # also refresh examples/certificates/

Question: Are the motors of my robot strong enough for this motion?
Topic: Robots
"""

from __future__ import annotations

import copy
import json
import sys

import numpy as np
from scipy.interpolate import CubicSpline

from englib_cert import (ENGLIB_HOME, RobotTooWeak, check, joint_torques, robot_torque_certificate,
                         spline_path)

JOINTS = ["base", "shoulder", "elbow", "forearm", "wrist", "hand"]
FRAMES = [
    {"name": "upper arm", "moves": [("shift", [0, 0, 0.34]), ("hinge", "z", "base"),
                                    ("hinge", "y", "shoulder")]},
    {"name": "lower arm", "on": "upper arm", "moves": [
        ("shift", [0, 0, 0.42]), ("hinge", "y", "elbow"), ("hinge", "z", "forearm")]},
    {"name": "tool", "on": "lower arm", "moves": [
        ("shift", [0, 0, 0.40]), ("hinge", "y", "wrist"), ("hinge", "z", "hand")]}]


def rod(name, mass, length, radius):
    """A solid cylinder along the third axis of its frame."""
    side = round(mass * (3 * radius ** 2 + length ** 2) / 12, 6)
    return {"name": name, "frame": name, "mass": mass, "centre": [0, 0, length / 2],
            "inertia": {"xx": side, "yy": side, "zz": round(mass * radius ** 2 / 2, 6)}}


LINKS = [rod("upper arm", 8, 0.42, 0.07), rod("lower arm", 5, 0.40, 0.06),
         rod("tool", 3, 0.18, 0.05)]
#: the waypoints (rad); the motion starts and ends at rest
WAY = [[-1.1, 0.75, 0.75, 0, 0.6, 0], [0, 0.2, 1.3, 0, 0.9, 0.6], [1.1, 0.75, 0.75, 0, 0.6, 1.2]]
#: the largest torques (N m), after friction
LIMITS = [60, 75, 30, 10, 10, 5]


def plan(time):
    """The arguments, when each of the two parts takes ``time``."""
    spline = CubicSpline(np.array([0, 1, 2]) * time, WAY, bc_type="clamped")
    return {"joints": JOINTS, "frames": FRAMES, "links": LINKS, "pieces": spline_path(spline),
            "times": [time, time]}


def main() -> int:
    quick, slow = 0.4, 0.7
    hold = [joint_torques(**{**plan(1), "pieces": [[[v] for v in w]], "times": [1]}, at=[0])[0]
            for w in WAY]
    held = all(abs(t) <= top for row in hold for t, top in zip(row, LIMITS))
    print(f"at rest       the shoulder needs at most {max(abs(r[1]) for r in hold):.1f} N m")
    try:
        robot_torque_certificate(**plan(quick), torques=LIMITS)
        found = "strong enough"
    except RobotTooWeak as e:
        found = str(e)
    print(f"quick         {found}")
    slower = robot_torque_certificate(**plan(slow), torques=LIMITS)
    heavier = copy.deepcopy(slower)
    heavier["links"][2]["mass"] = 5
    results = check([slower, heavier])
    for name, result in zip(("slower", "heavier tool"), results):
        print(f"{name:13} {result.summary if result.ok else 'REFUSED: ' + str(result.error)}")
    if "--write" in sys.argv:
        path = ENGLIB_HOME / "examples" / "certificates"
        for prefix, cert in (("valid", slower), ("invalid", heavier)):
            (path / f"{prefix}_robot_torque.json").write_text(json.dumps(cert, indent=1) + "\n")
    return 0 if held and "needs" in found and [r.ok for r in results] == [True, False] else 1


if __name__ == "__main__":
    sys.exit(main())
