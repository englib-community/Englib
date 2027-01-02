#!/usr/bin/env python3
"""Does the robot place the part within 0.5 mm, whatever the errors of its joints? Invented data.

An arm with six joints places a part on three spots. Each joint stops within a small angle, and the
lengths of the links are known within a tolerance. A simulation with random errors finds no bad
case, but it shows only the cases that it tried. The certificate covers every combination.

Cases:
* ``as built``: lengths within 0.1 mm: refused, and the message names the largest shares;
* ``calibrated``: lengths known within 0.02 mm after a calibration: proved.

Usage:
    python3 robot_pose.py            # build, check, print a summary
    python3 robot_pose.py --write    # also refresh examples/certificates/

Question: How accurately can my robot place a part?
Topic: Robots
"""

from __future__ import annotations

import json
import sys

import numpy as np

from englib_cert import ENGLIB_HOME, check, robot_pose_certificate, tool_points

ANGLES = ["base", "shoulder", "elbow", "forearm", "wrist", "hand"]
LENGTHS = ["upper arm length", "forearm length", "tool length"]
#: lengths in mm; each has an error, which is a joint that slides and stands at 0
FRAMES = [{"name": "tool", "moves": [
    ("shift", [0, 0, 340]), ("hinge", "z", "base"), ("hinge", "y", "shoulder"),
    ("shift", [0, 0, 420]), ("slide", "z", "upper arm length"), ("hinge", "y", "elbow"),
    ("hinge", "z", "forearm"), ("shift", [0, 0, 400]), ("slide", "z", "forearm length"),
    ("hinge", "y", "wrist"), ("hinge", "z", "hand"), ("shift", [0, 0, 180]),
    ("slide", "z", "tool length")]}]
#: two points of the part
POINTS = [{"name": "part centre", "frame": "tool", "at": [0, 0, 0]},
          {"name": "part corner", "frame": "tool", "at": [30, 20, 0]}]
#: the three spots, as joint values (rad)
SPOTS = [[0.3, 0.6, 1.2, 0, 1.34, 0.3], [0, 0.7, 1.1, 0, 1.34, 0], [-0.4, 0.5, 1.4, 0, 1.24, -0.4]]
#: largest error of each joint (rad), from repeated measurements
ANGLE_ERROR = 0.0001
TOLERANCE = 0.5
TRIALS = 20000


def problem(length_error):
    return {"joints": ANGLES + LENGTHS, "frames": FRAMES, "points": POINTS,
            "poses": [q + [0, 0, 0] for q in SPOTS]}, [ANGLE_ERROR] * 6 + [length_error] * 3


def sampled(length_error) -> float:
    """The largest distance from the target in a simulation with random errors."""
    robot, errors = problem(length_error)
    rng, worst = np.random.default_rng(1), 0.0
    exact = np.array(tool_points(**robot))
    for k, q in enumerate(robot["poses"]):
        tried = np.array(q) + rng.uniform(-1, 1, (TRIALS, len(q))) * errors
        at = np.array(tool_points(**{**robot, "poses": tried.tolist()}))
        worst = max(worst, np.linalg.norm(at - exact[k], axis=2).max())
    return worst


def main() -> int:
    certs = []
    for length_error in (0.1, 0.02):
        robot, errors = problem(length_error)
        certs.append(robot_pose_certificate(**robot, errors=errors, tolerance=TOLERANCE))
    results = check(certs)
    for name, length_error, result in zip(("as built", "calibrated"), (0.1, 0.02), results):
        print(f"{name:11} {TRIALS} random trials per spot: at most {sampled(length_error):.3f} mm")
        print(f"{'':11} {result.summary if result.ok else 'REFUSED: ' + str(result.error)}")
    if "--write" in sys.argv:
        path = ENGLIB_HOME / "examples" / "certificates"
        for prefix, cert in zip(("invalid", "valid"), certs):
            (path / f"{prefix}_robot_pose.json").write_text(json.dumps(cert, indent=1) + "\n")
    return 0 if [r.ok for r in results] == [False, True] else 1


if __name__ == "__main__":
    sys.exit(main())
