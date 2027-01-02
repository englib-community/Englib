#!/usr/bin/env python3
"""Which wall measure, or which assumption, is wrong? All data are invented.

Two rooms and the wall between them were measured along one line, and an overall length. The
survey also assumes that this wall has the thickness of another wall that could be measured. The
checker proves which of these cannot all be true, that none of them can be left out of the
quarrel, and that the rest agree once the reading of the wall is set aside: it is in both
quarrels, so it is the one to measure again first.

Cases:
* ``conflict``: certified, with the two quarrels and the reading to set aside;
* ``padded`` (tampered): a conflict with a member that plays no part: refused;
* ``wrong_repair`` (tampered): dropping room 1 only: refused, with what still disagrees.

Usage:
    python3 wall_conflict.py            # build, check, print a summary
    python3 wall_conflict.py --write    # also refresh examples/certificates/

Question: My measures contradict each other: which ones should I go and check?
Topic: Surveying and drawings
"""

from __future__ import annotations

import copy
import json
import sys

from englib_cert import ENGLIB_HOME, check, minimal_conflict_certificate

UNKNOWNS = ["a", "b", "east", "w"]
#: name, terms, least and greatest value in mm
ROWS = [("room 1", {"a": 1}, 3405, 3415), ("room 2", {"east": 1, "b": -1}, 2885, 2895),
        ("wall", {"b": 1, "a": -1}, 195, 201), ("overall", {"east": 1}, 6560, 6570),
        ("same thickness", {"b": 1, "a": -1, "w": -1}, 0, 0), ("other wall", {"w": 1}, 255, 265)]


def certificate() -> dict:
    return minimal_conflict_certificate(unknowns=UNKNOWNS, rows=ROWS,
                                        assumptions=["same thickness"])


def main() -> int:
    good = certificate()
    padded = copy.deepcopy(good)
    padded["conflicts"][0]["without"] = padded["conflicts"][0]["without"][1:]
    wrong_repair = copy.deepcopy(good)
    wrong_repair["repair"]["dropped"] = ["room 1"]
    results = check([good, padded, wrong_repair])
    for name, result in zip(("conflict", "padded", "wrong_repair"), results):
        print(f"{name:13} {result.verdict if result.ok else 'REFUSED: ' + str(result.error)}")
    print("to check on site:", ", ".join(good["repair"]["dropped"]))
    if "--write" in sys.argv:
        for prefix, cert in (("valid", good), ("invalid", wrong_repair)):
            path = ENGLIB_HOME / "examples" / "certificates" / f"{prefix}_minimal_conflict.json"
            path.write_text(json.dumps(cert, indent=1) + "\n")
    return 0 if [r.ok for r in results] == [True, False, False] else 1


if __name__ == "__main__":
    sys.exit(main())
