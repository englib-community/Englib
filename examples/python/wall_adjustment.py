#!/usr/bin/env python3
"""The best values of walls and rooms from more readings than unknowns. All data are invented.

Along one side of a building, faces of walls stand at unknown places. Five distances were read
with a laser, the short ones to 2 mm and the overall one to 4 mm (standard uncertainties). The
checker proves how close the adjusted places are to the exact least-squares ones, how uncertain
the overall length is, and that no reading is more than 3 standard deviations off.

Cases:
* ``adjusted``: certified;
* ``precise`` (tampered): a smaller variance of the overall length than the readings give: refused;
* ``strict`` (tampered): every reading within a tenth of a standard deviation: refused, with the
  readings that are not.

Usage:
    python3 wall_adjustment.py            # build, check, print a summary
    python3 wall_adjustment.py --write    # also refresh examples/certificates/

Question: I measured more than I needed: which values do I keep, and how sure are they?
Topic: Surveying and drawings
"""

from __future__ import annotations

import copy
import json
import sys

from englib_cert import ENGLIB_HOME, check, least_squares_certificate

#: name, terms, reading in mm, standard uncertainty in mm
READINGS = [("room 1", {"a": 1}, 3412, 2), ("wall", {"b": 1, "a": -1}, 198, 2),
            ("room 2", {"east": 1, "b": -1}, 2891, 2), ("room 1 with wall", {"b": 1}, 3611, 2),
            ("overall", {"east": 1}, 6499, 4)]


def certificate() -> dict:
    return least_squares_certificate(unknowns=["a", "b", "east"], rows=READINGS,
                                     variances=[{"east": 1}], fit=3)


def main() -> int:
    good = certificate()
    precise = copy.deepcopy(good)
    precise["variances"][0]["atMost"] = "1"
    strict = copy.deepcopy(good)
    strict["fit"] = "1/10"
    results = check([good, precise, strict])
    for name, result in zip(("adjusted", "precise", "strict"), results):
        print(f"{name:10} {result.verdict if result.ok else 'REFUSED: ' + str(result.error)}")
    if "--write" in sys.argv:
        for prefix, cert in (("valid", good), ("invalid", precise)):
            path = ENGLIB_HOME / "examples" / "certificates" / f"{prefix}_least_squares.json"
            path.write_text(json.dumps(cert) + "\n")
    return 0 if [r.ok for r in results] == [True, False, False] else 1


if __name__ == "__main__":
    sys.exit(main())
