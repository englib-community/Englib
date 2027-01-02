#!/usr/bin/env python3
"""Does a high-pressure shutdown meet its target between yearly tests? Invented data.

Three pressure sensors (two must agree), one logic unit and two valves (one closing is enough).
Some failures show only at the yearly test, some are reported by diagnostics, and a few strike
all channels of a group together. The target: down with probability at most 1 in 200 on average.

Cases:
* ``two_valves``: certified: the bound from above meets the target;
* ``one_valve``: certified bad news: with a single valve the probability is above the target;
* ``hopeful`` (tampered): the two-valve bound claimed for the single valve: refused.

Usage:
    python3 safety_valve.py            # build, check, print a summary
    python3 safety_valve.py --write    # also refresh examples/certificates/

Question: Is my redundant protection system reliable enough for its test interval?
Topic: Reliability, risk and quality
"""

from __future__ import annotations

import copy
import json
import sys

from englib_cert import ENGLIB_HOME, channel_group, check, demand_failure_certificate

YEAR = 8760  # hours
TARGET = "0.005"


def design(valves: int) -> list:
    sensors = channel_group("pressure sensors", 3, 2, undetected="1e-6", detected="4e-6",
                            beta="0.05", beta_detected="0.02", test_interval=YEAR, repair=8,
                            restore=8)
    logic = channel_group("logic unit", 1, 1, undetected="5e-8", test_interval=YEAR, repair=8)
    closing = channel_group("valves", valves, 1, undetected="3e-6", beta="0.05",
                            test_interval=YEAR, repair=24)
    return [sensors, logic, closing]


def main() -> int:
    two_valves = demand_failure_certificate(design(2))
    one_valve = demand_failure_certificate(design(1), more_than=TARGET)
    hopeful = copy.deepcopy(demand_failure_certificate(design(1)))
    hopeful["atMost"] = two_valves["atMost"]
    results = check([two_valves, one_valve, hopeful])
    for name, result in zip(("two_valves", "one_valve", "hopeful"), results):
        print(f"{name:11} {result.verdict if result.ok else 'REFUSED: ' + str(result.error)}")
    if "--write" in sys.argv:
        for prefix, cert in (("valid", two_valves), ("invalid", hopeful)):
            path = ENGLIB_HOME / "examples" / "certificates"
            (path / f"{prefix}_demand_failure_probability.json").write_text(
                json.dumps(cert, indent=1) + "\n")
    return 0 if [r.ok for r in results] == [True, True, False] else 1


if __name__ == "__main__":
    sys.exit(main())
