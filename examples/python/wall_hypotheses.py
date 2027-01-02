#!/usr/bin/env python3
"""Are the suppositions of a survey still standing? All data are invented.

The two rooms along one line, and the wall between them, were read with a laser; so was the
overall length, and the wall at a door. A drawing would like to suppose that the wall has the
thickness of another wall that was measured (within 2 mm), that the two rooms are equally long
(within 10 mm), and that a third wall, never measured, has the same thickness too. The checker
rejects the first two, with how small a departure it was certain to see, and says of the third
that no reading can ever show whether it is wrong.

Cases:
* ``tested``: certified: two hypotheses rejected, and one that nothing can show;
* ``on_the_hypothesis`` (tampered): a rejection that rests on a supposition: refused;
* ``too_sharp`` (tampered): a claim to see smaller departures than the readings allow: refused.

Usage:
    python3 wall_hypotheses.py            # build, check, print a summary
    python3 wall_hypotheses.py --write    # also refresh examples/certificates/

Question: Do my measures contradict the square, straight or equal that I assumed?
Topic: Surveying and drawings
"""

from __future__ import annotations

import copy
import json
import sys

from englib_cert import ENGLIB_HOME, check, hypothesis_test_certificate

UNKNOWNS = ["a", "b", "east", "w", "other"]
#: name, terms, least and greatest value in mm
ROWS = [("room 1", {"a": 1}, 3405, 3415), ("room 2", {"east": 1, "b": -1}, 2885, 2895),
        ("wall at door", {"b": 1, "a": -1}, 195, 201), ("overall", {"east": 1}, 6495, 6505),
        ("other wall", {"w": 1}, 255, 265),
        ("same thickness", {"b": 1, "a": -1, "w": -1}, -2, 2),
        ("equal rooms", {"a": 1, "b": 1, "east": -1}, -10, 10),
        ("third wall", {"other": 1, "w": -1}, -2, 2)]
HYPOTHESES = ["same thickness", "equal rooms", "third wall"]


def certificate() -> dict:
    return hypothesis_test_certificate(unknowns=UNKNOWNS, rows=ROWS, hypotheses=HYPOTHESES)


def main() -> int:
    good = certificate()
    on_the_hypothesis = copy.deepcopy(good)
    on_the_hypothesis["tests"][0]["rejected"]["using"] = [[5, "1"]]
    too_sharp = copy.deepcopy(good)
    too_sharp["tests"][0]["detect"] = [[2, "1"]]
    results = check([good, on_the_hypothesis, too_sharp])
    for name, result in zip(("tested", "on_the_hypothesis", "too_sharp"), results):
        print(f"{name:18} {result.verdict if result.ok else 'REFUSED: ' + str(result.error)}")
    if "--write" in sys.argv:
        for prefix, cert in (("valid", good), ("invalid", on_the_hypothesis)):
            path = ENGLIB_HOME / "examples" / "certificates" / f"{prefix}_hypothesis_test.json"
            path.write_text(json.dumps(cert, indent=1) + "\n")
    return 0 if [r.ok for r in results] == [True, False, False] else 1


if __name__ == "__main__":
    sys.exit(main())
