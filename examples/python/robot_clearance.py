#!/usr/bin/env python3
"""Does a robot arm hit the post between two checked positions? Invented data.

An arm with six joints moves a part past a post. Its description is a URDF file with capsules. A
planner looked at some positions along the path, and each of them was clear. The certificate
covers every moment: the checker places the arm at the middle of each part of the motion, adds how
far each link can go during this part, and needs a plane between the link and the post.

Cases:
* ``through``: the straight move in joint values, clear at all six sampled positions; the forearm
  hits the post between two of them, and the search says when;
* ``around``: a smooth curve (a cubic spline) through a point further back: certified;
* ``post moved``: the same certificate with the post 12 cm nearer: refused.

Usage:
    python3 robot_clearance.py            # build, check, print a summary
    python3 robot_clearance.py --write    # also refresh examples/certificates/

Question: Does my robot hit something between two positions that I checked?
Topic: Robots
"""

from __future__ import annotations

import copy
import json
import sys

import numpy as np
from scipy.interpolate import CubicSpline

from englib_cert import (ENGLIB_HOME, RobotTooNear, check, joint_path,
                         robot_clearance_certificate, robot_from_urdf, spline_path)

#: name, parent, type, origin (xyz), axis, and the capsule of the link: from, to, radius
LINKS = [("shoulder", "base", "revolute", "0 0 0.34", "0 0 1", (0, 0, 0, 0.12), 0.08),
         ("upper_arm", "shoulder", "revolute", "0 0 0", "0 1 0", (0, 0, 0.21, 0.42), 0.07),
         ("forearm", "upper_arm", "revolute", "0 0 0.42", "0 1 0", (0, 0, 0.2, 0.4), 0.06),
         ("wrist", "forearm", "revolute", "0 0 0.4", "0 0 1", (0, 0, 0.02, 0.06), 0.05),
         ("hand", "wrist", "revolute", "0 0 0.06", "0 1 0", (0, 0, 0.06, 0.12), 0.045),
         ("tool", "hand", "revolute", "0 0 0.12", "0 0 1", (0, 0, 0.05, 0.1), 0.03)]


def description() -> str:
    """The robot as a URDF file."""
    link = ('<link name="{}"><collision><origin xyz="{} {} {}"/><geometry><cylinder length="{}" '
            'radius="{}"/></geometry></collision></link>')
    joint = ('<joint name="{0} joint" type="{2}"><parent link="{1}"/><child link="{0}"/>'
             '<origin xyz="{3}"/><axis xyz="{4}"/><limit lower="-2.9" upper="2.9" '
             'effort="0" velocity="0"/></joint>')
    parts = [link.format("base", 0, 0, 0.13, 0.26, 0.09)]
    for name, parent, kind, origin, axis, (x, y, z, length), radius in LINKS:
        parts += [link.format(name, x, y, z, length, radius),
                  joint.format(name, parent, kind, origin, axis)]
    return f'<robot name="arm">{"".join(parts)}</robot>'


ROBOT = robot_from_urdf(description())
#: a slim post and the floor, as boxes
POST = {"name": "post", "radius": 0, "points": [[x, y, z] for x in (0.55, 0.58)
                                                for y in (-0.015, 0.015) for z in (0, 1)]}
FLOOR = {"name": "floor", "radius": 0, "points": [[x, y, z] for x in (-2, 2) for y in (-2, 2)
                                                  for z in (-0.1, 0)]}
#: links that are joined, and the base on the floor
NEIGHBOURS = [("base", "shoulder"), ("shoulder", "upper_arm"), ("base", "upper_arm"),
              ("upper_arm", "forearm"), ("forearm", "wrist"), ("forearm", "hand"),
              ("wrist", "hand"), ("wrist", "tool"), ("hand", "tool")]
START = [-1.1, 0.75, 0.75, 0.0, 0.6, 0.0]
GOAL = [1.1, 0.75, 0.75, 0.0, 0.6, 1.2]
#: a point further back, for the way around
BACK = [0.0, -0.35, 1.5, 0.0, 0.9, 0.6]


def certificate(pieces, clearance=0.02):
    return robot_clearance_certificate(
        joints=ROBOT["joints"], frames=ROBOT["frames"], bodies=[*ROBOT["bodies"], POST, FLOOR],
        pieces=pieces, clearance=clearance, limits=ROBOT["limits"], may_touch=NEIGHBOURS)


def main() -> int:
    straight = joint_path([START, GOAL])
    # what a planner does: look at six positions
    for t in np.linspace(0, 1, 6):
        q = [float(a) + t * float(b) for a, b in straight[0]]
        certificate(joint_path([q, q]))
    try:
        certificate(straight)
        through = "not found"
    except RobotTooNear as e:
        through = str(e)
    print(f"through      clear at 6 positions, but {through}")
    way = CubicSpline([0, 1, 2], [START, BACK, GOAL], bc_type="clamped")
    around = certificate(spline_path(way))
    moved = copy.deepcopy(around)
    post = next(b for b in moved["bodies"] if b["name"] == "post")
    post["points"] = [[f"{round(100 * x) - 12}/100", f"{round(1000 * y)}/1000", z] for x, y, z in POST["points"]]
    results = check([around, moved])
    for name, result in zip(("around", "post moved"), results):
        print(f"{name:12} {result.summary if result.ok else 'REFUSED: ' + str(result.error)}")
    if "--write" in sys.argv:
        path = ENGLIB_HOME / "examples" / "certificates"
        for prefix, cert in (("valid", around), ("invalid", moved)):
            (path / f"{prefix}_robot_clearance.json").write_text(json.dumps(cert, indent=1) + "\n")
    return 0 if "overlap" in through and [r.ok for r in results] == [True, False] else 1


if __name__ == "__main__":
    sys.exit(main())
