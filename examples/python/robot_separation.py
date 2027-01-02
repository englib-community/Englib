#!/usr/bin/env python3
"""Does the robot stand still before a person reaches it? Invented data.

A scanner measures how near a person is. Far away the robot moves fast, nearer it moves slowly, and
very near it stops. Somebody checked each field by itself: from its speed, the robot can stop in
time. But nobody checked the step between the fields: the robot needs time to slow down, and the
person is already in the next field while it is still fast.

Cases:
* ``each alone``: each field is enough to stop from its speed, but the robot still moves too fast
  when the person reaches the second one: refused;
* ``computed``: the smallest fields that are enough, rounded up to 1 cm: proved.

Usage:
    python3 robot_separation.py            # build, check, print a summary
    python3 robot_separation.py --write    # also refresh examples/certificates/

Question: Does my robot stop before a person reaches it?
Topic: Robots
"""

from __future__ import annotations

import json
import sys

from englib_cert import ENGLIB_HOME, check, robot_separation_certificate

#: m, s; the speeds of the robot from the widest field to the nearest
CELL = {"person_speed": 2, "reaction": 0.15, "deceleration": 4, "error": 0.05, "clearance": 0.1}
SPEEDS = [1.5, 0.25]


def main() -> int:
    alone = [robot_separation_certificate(speeds=[v], **CELL) for v in SPEEDS]
    distances = [c["fields"][0]["distance"] for c in alone]
    cases = {"each alone": robot_separation_certificate(speeds=SPEEDS, distances=distances, **CELL),
             "computed": robot_separation_certificate(speeds=SPEEDS, **CELL)}
    single = check(alone)
    results = check(list(cases.values()))
    for (name, cert), result in zip(cases.items(), results):
        fields = ", ".join(f"{f['speed']} m/s until {f['distance']} m" for f in cert["fields"])
        print(f"{name:11} {fields}")
        print(f"{'':11} {result.summary if result.ok else 'REFUSED: ' + str(result.error)}")
    if "--write" in sys.argv:
        path = ENGLIB_HOME / "examples" / "certificates"
        for prefix, cert in zip(("invalid", "valid"), cases.values()):
            (path / f"{prefix}_robot_separation.json").write_text(json.dumps(cert, indent=1) + "\n")
    return 0 if all(r.ok for r in single) and [r.ok for r in results] == [False, True] else 1


if __name__ == "__main__":
    sys.exit(main())
