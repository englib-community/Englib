#!/usr/bin/env python3
"""Is the room square, and does the tape agree with itself? All data are invented.

A room drawn 4000 mm by 3000 mm: the four walls and one diagonal are measured to 2 mm, and each
corner is taken to be within 30 mm of the drawing. The checker proves between which limits the
other diagonal lies, without it having been measured, and so how far from square the room can be.
When the other diagonal is then read 30 mm too long, it proves that no shape of the room meets all
six distances.

Cases:
* ``room``: certified: the limits of the unmeasured diagonal;
* ``sixth``: certified: with the sixth distance, no positions fit;
* ``too_sharp`` (tampered): narrower limits than the measures give: refused.

Usage:
    python3 room_diagonals.py            # build, check, print a summary
    python3 room_diagonals.py --write    # also refresh examples/certificates/

Question: I cannot measure that diagonal: how long is it, from what I did measure?
Topic: Surveying and drawings
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction

from englib_cert import ENGLIB_HOME, check, distance_network_certificate

#: name, drawing position in mm, how far it may be from it; A is the origin and AB the x axis
CORNERS = [("A", [0, 0], [0, 0]), ("B", [4000, 0], [30, 0]),
           ("C", [4000, 3000], [30, 30]), ("D", [0, 3000], [30, 30])]
#: name, from, to, least and greatest length in mm
MEASURED = [("AB", "A", "B", 4003, 4007), ("BC", "B", "C", 2996, 3000),
            ("CD", "C", "D", 3999, 4003), ("DA", "D", "A", 2998, 3002),
            ("AC", "A", "C", 5008, 5012)]


def certificate(measured=MEASURED) -> dict:
    return distance_network_certificate(points=CORNERS, distances=measured, ranges=[("B", "D")])


def main() -> int:
    room = certificate()
    sixth = certificate(MEASURED + [("BD", "B", "D", 5034, 5038)])
    too_sharp = copy.deepcopy(room)
    too_sharp["ranges"][0]["low"] = too_sharp["ranges"][0]["high"]
    results = check([room, sixth, too_sharp])
    for name, result in zip(("room", "sixth", "too_sharp"), results):
        print(f"{name:10} {result.verdict if result.ok else 'REFUSED: ' + str(result.error)}")
    found = room["ranges"][0]
    print(f"diagonal BD between {float(Fraction(found['low'])):.1f} and "
          f"{float(Fraction(found['high'])):.1f} mm")
    if "--write" in sys.argv:
        for prefix, cert in (("valid", room), ("invalid", too_sharp)):
            path = ENGLIB_HOME / "examples" / "certificates" / f"{prefix}_distance_network.json"
            path.write_text(json.dumps(cert) + "\n")
    return 0 if [r.ok for r in results] == [True, True, False] else 1


if __name__ == "__main__":
    sys.exit(main())
