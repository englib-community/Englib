#!/usr/bin/env python3
"""Does this P&ID balance, and does every vessel have a relief path? And does this duct
diagram balance?

A separator V-101 takes 12 kg/s from the feed pump P-101 and splits it: 4 kg/s of gas to the
compressor C-201 and 8 kg/s of liquid to the tank T-301. Two safety valves, PSV-101A and
PSV-101B (9 kg/s each), protect V-101; they discharge to the flare header FH-1 and the flare
FL-1. The relief study gives V-101 a relief load of 15 kg/s. The process lines have block
valves; the lines to and from the safety valves have none (or have valves locked open).

An air-handling unit AHU-1 supplies 3600 m³/h through two branches to four air terminals of
900 m³/h each.

Proved: the flows balance at every node, so the sources give exactly what the sinks take; each
flow goes the drawn way, within its line's capacity; V-101 has a relief path through lines with
no isolation valve, in their drawn direction, and its safety valves can pass at least its
relief load.

Refused, each with the reason an engineer would give:
* the liquid line carries 7 kg/s instead of 8: V-101 does not balance;
* block valves under both safety valves: no relief path;
* the line to the flare drawn the wrong way (from the flare to the header): no relief path,
  since the relief path must follow the drawn direction of flow;
* only one safety valve (9 kg/s) for a relief load of 15 kg/s: not enough capacity;
* the gas line drawn backwards, with a negative flow;
* the feed line too small for 12 kg/s;
* an air terminal set to 1000 m³/h: the duct diagram does not balance.

The numbers are made up for the example. This says nothing about a real plant or its safety.

Usage:
    python3 flow_network_plant.py            # build, check, print a summary
    python3 flow_network_plant.py --write    # also refresh examples/certificates/

Topic: Pipes, pumps, tanks and water
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, flow_network_certificate

NODES = [("P-101", "source", 12), ("V-101", "vessel", 15), ("C-201", "sink", 4),
         ("T-301", "sink", 8), ("PSV-101A", "relief", 9), ("PSV-101B", "relief", 9),
         ("FH-1", "junction"), ("FL-1", "disposal")]
LINES = [{"id": "L-101", "from": "P-101", "to": "V-101", "flow": 12, "capacity": 20,
          "isolation": True},
         {"id": "L-102", "from": "V-101", "to": "C-201", "flow": 4, "isolation": True},
         {"id": "L-103", "from": "V-101", "to": "T-301", "flow": 8, "isolation": True},
         ("L-104", "V-101", "PSV-101A", 0), ("L-105", "V-101", "PSV-101B", 0),
         ("L-106", "PSV-101A", "FH-1", 0), ("L-107", "PSV-101B", "FH-1", 0),
         ("L-108", "FH-1", "FL-1", 0)]


def plant(nodes=NODES, lines=LINES):
    """The certificate for these nodes and lines."""
    return flow_network_certificate(nodes=nodes, lines=lines, unit="kg/s")


def line_id(w):
    """The id of a line given as a tuple or a dict."""
    return w["id"] if isinstance(w, dict) else w[0]


def replace(lines, lid, new):
    """The lines with ``lid`` replaced by ``new`` (left out if ``new`` is None)."""
    return [new if line_id(w) == lid else w for w in lines if new is not None or line_id(w) != lid]


AIR = [("AHU-1", "source", 3600), ("D1", "junction"), ("D2", "junction")] + [
    (f"T{i}", "sink", 900) for i in range(1, 5)]
DUCTS = [{"id": "S1", "from": "AHU-1", "to": "D1", "flow": 1800, "capacity": 2000},
         {"id": "S2", "from": "AHU-1", "to": "D2", "flow": 1800, "capacity": 2000}] + [
    {"id": f"S{i + 2}", "from": "D1" if i <= 2 else "D2", "to": f"T{i}", "flow": 900,
     "capacity": 1000} for i in range(1, 5)]


def hvac(nodes=AIR, ducts=DUCTS):
    """The certificate for the duct diagram."""
    return flow_network_certificate(nodes=nodes, lines=ducts, unit="m3/h")


GOOD = {"flow_network_separator": plant(), "flow_network_ducts": hvac()}
BAD = {
    "flow_network_separator_unbalanced": plant(lines=replace(LINES, "L-103", {
        "id": "L-103", "from": "V-101", "to": "T-301", "flow": 7, "isolation": True})),
    "flow_network_separator_blocked_relief": plant(lines=[
        {"id": w[0], "from": w[1], "to": w[2], "flow": w[3], "isolation": True}
        if line_id(w) in ("L-104", "L-105") else w for w in LINES]),
    "flow_network_separator_one_psv": plant(
        [v for v in NODES if v[0] != "PSV-101B"],
        replace(replace(LINES, "L-105", None), "L-107", None)),
    "flow_network_separator_reversed": plant(lines=replace(LINES, "L-102", {
        "id": "L-102", "from": "C-201", "to": "V-101", "flow": -4, "isolation": True})),
    "flow_network_separator_flare_reversed": plant(lines=replace(LINES, "L-108",
                                                                 ("L-108", "FL-1", "FH-1", 0))),
    "flow_network_separator_small_feed": plant(lines=replace(LINES, "L-101", {
        "id": "L-101", "from": "P-101", "to": "V-101", "flow": 12, "capacity": 10,
        "isolation": True})),
    "flow_network_ducts_unbalanced": hvac(AIR[:-1] + [("T4", "sink", 1000)],
                                          DUCTS[:-1] + [{"id": "S6", "from": "D2", "to": "T4",
                                                         "flow": 1000}]),
}


def main() -> int:
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:55s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, group in (("valid", GOOD), ("invalid", BAD)):
            for name, c in group.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
