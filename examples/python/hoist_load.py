#!/usr/bin/env python3
"""How often is a hoist overloaded, when loads and capacity are only roughly known? Invented data.

The load on a hoist is a part plus its lifting gear; the capacity depends on the wear of the rope.
Each is known only as ranges with how often each range occurs, not as a curve. The checker bounds
how often the load passes the capacity: once if the three are independent, and once with nothing
assumed about them, as when heavy parts tend to come with heavy gear.

Cases:
* ``independent``: certified: the bound with independent inputs;
* ``any_dependence``: certified: the larger bound that needs no such assumption;
* ``hopeful`` (tampered): the independent bound claimed without independence: refused.

Usage:
    python3 hoist_load.py            # build, check, print a summary
    python3 hoist_load.py --write    # also refresh examples/certificates/

Question: How likely is it to exceed the limit, if I only know rough ranges and frequencies?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import copy
import json
import sys

from englib_cert import ENGLIB_HOME, check, exceedance_probability_certificate, inp

#: name, ranges (least, greatest, how often) in kg
INPUTS = [("part", [(400, 600, "0.7"), (600, 800, "0.25"), (800, 900, "0.05")]),
          ("gear", [(20, 40, "0.9"), (40, 120, "0.1")]),
          ("capacity", [(950, 1000, "0.85"), (850, 950, "0.15")])]
#: load minus capacity: above 0 is an overload
OVERLOAD = inp(0) + inp(1) - inp(2)


def certificate(independent: bool) -> dict:
    return exceedance_probability_certificate(formula=OVERLOAD, inputs=INPUTS, high=0,
                                              independent=independent)


def main() -> int:
    independent, any_dependence = certificate(True), certificate(False)
    hopeful = copy.deepcopy(any_dependence)
    hopeful["atMost"] = independent["atMost"]
    results = check([independent, any_dependence, hopeful])
    for name, result in zip(("independent", "any_dependence", "hopeful"), results):
        print(f"{name:15} {result.verdict if result.ok else 'REFUSED: ' + str(result.error)}")
    print("overload at most", independent["atMost"], "if independent, and",
          any_dependence["atMost"], "whatever the dependence")
    if "--write" in sys.argv:
        for prefix, cert in (("valid", any_dependence), ("invalid", hopeful)):
            path = ENGLIB_HOME / "examples" / "certificates"
            (path / f"{prefix}_exceedance_probability.json").write_text(
                json.dumps(cert, indent=1) + "\n")
    return 0 if [r.ok for r in results] == [True, True, False] else 1


if __name__ == "__main__":
    sys.exit(main())
