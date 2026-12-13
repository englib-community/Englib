#!/usr/bin/env python3
"""Is this one-line diagram sound? Checks on the parts and cables exported from it.

The supply of a small workshop. A transformer T1 feeds the main breaker Q0 and the main bus B0.
From B0: breaker Q1 to the lighting board (16 A), breaker Q2 to a motor (32 A), and breaker Q3
to a sub-board B1. From B1: breakers Q4 and Q5 to two socket circuits (20 A each). A standby
generator G1 can feed B0 through a tie that is normally open.

Proved: every load is fed and sits behind a breaker, there is no loop (the open tie is left
out), and no cable or breaker carries more than its rating, for any AC currents that obey
Kirchhoff's law (the current in a cable is at most the sum of the loads it feeds).

Refused, each with the reason an engineer would give:
* the generator tie closed: a loop (two supplies in parallel);
* a socket circuit wired to the transformer before the main breaker: not protected at all;
* a socket circuit on a 2.5 mm² cable (25 A) wired straight to B1, with no breaker of its own:
  the nearest breaker upstream is Q3 (50 A), which cannot protect that cable;
* the cable from B0 to Q3 rated 35 A, but the sockets beyond draw up to 40 A: overloaded;
* Q4 rated 32 A on a 25 A cable: the breaker does not protect the cable;
* a load drawn with no cable to it: not fed.

The cable currents then go to a `cables` certificate (voltage drop), so the two checks use the
same numbers. Ratings and currents are made up for the example. This says nothing about a real
installation or its safety.

Usage:
    python3 circuit_topology_building.py            # build, check, print a summary
    python3 circuit_topology_building.py --write    # also refresh examples/certificates/

Topic: Electrical power and wiring
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, cable_currents, cables_from_topology, check,
                         circuit_topology_certificate)

NODES = [("T1", "source"), ("G1", "source"),
         ("Q0", "device", 125), ("B0", "bus"),
         ("Q1", "device", 20), ("lighting", "load", 16),
         ("Q2", "device", 40), ("motor", "load", 32),
         ("Q3", "device", 50), ("B1", "bus"),
         ("Q4", "device", 25), ("sockets 1", "load", 20),
         ("Q5", "device", 25), ("sockets 2", "load", 20)]
CABLES = [("W0", "T1", "Q0", 160), ("W00", "Q0", "B0", 160),
          {"id": "tie", "from": "G1", "to": "B0", "rating": 100, "open": True},
          ("W1a", "B0", "Q1", 160), ("W1", "Q1", "lighting", 25),
          ("W2a", "B0", "Q2", 160), ("W2", "Q2", "motor", 50),
          ("W3a", "B0", "Q3", 160), ("W3", "Q3", "B1", 63),
          ("W4a", "B1", "Q4", 63), ("W4", "Q4", "sockets 1", 32),
          ("W5a", "B1", "Q5", 63), ("W5", "Q5", "sockets 2", 32)]


def net(nodes=NODES, cables=CABLES):
    """The certificate for these parts and cables."""
    return circuit_topology_certificate(nodes=nodes, cables=cables)


def replace(cables, cid, new):
    """The cables with ``cid`` replaced by ``new``."""
    return [new if (c["id"] if isinstance(c, dict) else c[0]) == cid else c for c in cables]


GOOD = {"circuit_topology_workshop": net()}
BAD = {
    "circuit_topology_workshop_loop": net(cables=replace(CABLES, "tie",
                                                         ("tie", "G1", "B0", 100))),
    "circuit_topology_workshop_unprotected": net(NODES + [("sockets 3", "load", 6)],
                                                 CABLES + [("W6", "T1", "sockets 3", 25)]),
    "circuit_topology_workshop_thin_cable": net(NODES + [("sockets 3", "load", 6)],
                                                CABLES + [("W6", "B1", "sockets 3", 25)]),
    "circuit_topology_workshop_overloaded": net(cables=replace(CABLES, "W3a",
                                                               ("W3a", "B0", "Q3", 35))),
    "circuit_topology_workshop_breaker_too_big": net(
        [("Q4", "device", 32) if v[0] == "Q4" else v for v in NODES],
        replace(CABLES, "W4", ("W4", "Q4", "sockets 1", 25))),
    "circuit_topology_workshop_not_fed": net(NODES + [("heater", "load", 10)]),
}
# The voltage drop of the final circuits, with the same currents: copper (0.0225 Ω mm²/m when
# warm), at most 3 % of 230 V. Lengths in m, sections in mm².
FINAL = ["W1", "W2", "W4", "W5"]
DROP = cables_from_topology(GOOD["circuit_topology_workshop"], cables=FINAL,
                            resistivity="0.0225", length={"W1": 30, "W2": 20, "W4": 25, "W5": 35},
                            area={"W1": 4, "W2": 6, "W4": 4, "W5": 6}, max_drop="6.9")


def main() -> int:
    cur = cable_currents(GOOD["circuit_topology_workshop"])
    print("largest current in each cable (A):",
          ", ".join(f"{k} {float(v):g}" for k, v in cur.items()))
    certs = {**GOOD, "cables_workshop_drop": DROP}
    results = check(list(certs.values()) + list(BAD.values()))
    names = list(certs) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:55s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, group in (("valid", certs), ("invalid", BAD)):
            for name, c in group.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
