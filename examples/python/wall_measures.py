#!/usr/bin/env python3
"""Would a mistake in these wall measures have shown? All data are invented.

Along one side of a building, faces of walls stand at unknown places. Five distances were read
with a laser, each within 5 mm: the three rooms and walls one by one, and two longer ones that
overlap them. The checker proves what the other readings force on each one, and so the smallest
mistake in it that could not go unnoticed.

Cases:
* ``checked``: certified: every reading, from the others;
* ``overclaimed`` (tampered): a range narrower than the readings force: refused, with the true one;
* a reading with swapped digits is reported by name before any certificate is written.

Usage:
    python3 wall_measures.py            # build, check, print a summary
    python3 wall_measures.py --write    # also refresh examples/certificates/

Question: If one of my measures were wrong, would the others show it?
Topic: Surveying and drawings
"""

from __future__ import annotations

import copy
import json
import sys

from englib_cert import ENGLIB_HOME, check, linear_range_certificate

FACES = ["west", "a", "b", "east"]
#: name, from, to, reading in mm
READINGS = [("room 1", "west", "a", 3412), ("wall", "a", "b", 198), ("room 2", "b", "east", 2891),
            ("room 1 with wall", "west", "b", 3611), ("overall", "west", "east", 6499)]
TOLERANCE = 5


def rows(readings):
    origin = [("origin", {"west": 1}, 0, 0)]
    return origin + [(name, {end: 1, start: -1}, value - TOLERANCE, value + TOLERANCE)
                     for name, start, end, value in readings]


def certificate(readings=READINGS) -> dict:
    return linear_range_certificate(unknowns=FACES, rows=rows(readings),
                                    ranges=[name for name, *_ in readings])


def main() -> int:
    good = certificate()
    bad = copy.deepcopy(good)
    bad["ranges"][4]["high"] = "6500"
    results = check([good, bad])
    for name, result in zip(("checked", "overclaimed"), results):
        print(f"{name:12} {result.verdict if result.ok else 'REFUSED: ' + str(result.error)}")
    swapped = [(n, a, b, 6949 if n == "overall" else v) for n, a, b, v in READINGS]
    try:
        certificate(swapped)
        conflict = ""
    except ValueError as error:
        conflict = str(error)
    print(f"swapped      {conflict}")
    if "--write" in sys.argv:
        for prefix, cert in (("valid", good), ("invalid", bad)):
            path = ENGLIB_HOME / "examples" / "certificates" / f"{prefix}_linear_range.json"
            path.write_text(json.dumps(cert, indent=1) + "\n")
    return 0 if results[0].ok and not results[1].ok and "overall" in conflict else 1


if __name__ == "__main__":
    sys.exit(main())
