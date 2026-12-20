#!/usr/bin/env python3
"""Is the controller of a tank deterministic, free of deadlock, and can it reach every state?
All machines are invented.

A pump controller fills a tank: on ``start`` in automatic mode it fills, each ``tick`` adds 10 to
the level until it reaches 90, then the tank is full and each ``tick`` draws one unit until the
level falls to 50 and filling resumes. The level is an integer from 0 to 100, the mode an
enumeration. The ``state-machine`` certificate proves three things for every value of the
variables: no two transitions of a state and an event can both be enabled; every state that is
not final has an enabled transition; and every state is reached by a run from the start (the
checker replays it, 0, 10, …, 90).

Two drafts are refused. In one, filling stops at a level of at least 89 while it continues up to
89: at 89 both transitions are enabled, and the checker gives those values. In the other, the
full tank draws while the level is at least 51 and resumes filling at 49 or below: at 50 nothing
is enabled, a deadlock that the producer finds and the checker refuses.

Usage:
    python3 state_machine_tank.py            # build, check, print a summary
    python3 state_machine_tank.py --write    # also refresh examples/certificates/

Question: Can a controller get stuck, choose between two actions, or never reach a state?
Topic: Control
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, Deadlock, NotDeterministic, check,
                         state_machine_certificate)


def add(var, k):
    """The assignment ``var := var + k``."""
    return [{"variable": var, "const": k, "terms": [{"variable": var, "coefficient": 1}]}]


def below(var, high):
    return [{"variable": var, "high": high}]


def above(var, low):
    return [{"variable": var, "low": low}]


#: The controller.
TANK = {
    "states": ["idle", "filling", "full", "shutdown"], "final": ["shutdown"],
    "initial": "idle", "events": ["start", "tick", "stop"],
    "variables": [{"name": "level", "low": 0, "high": 100, "initial": 0},
                  {"name": "mode", "values": ["auto", "manual"], "initial": "auto"}],
    "transitions": [
        {"from": "idle", "event": "start", "to": "filling",
         "guard": [{"variable": "mode", "low": "auto", "high": "auto"}]},
        {"from": "idle", "event": "start", "to": "idle",
         "guard": [{"variable": "mode", "low": "manual", "high": "manual"}]},
        {"from": "idle", "event": "tick", "to": "idle"},
        {"from": "idle", "event": "stop", "to": "shutdown"},
        {"from": "filling", "event": "tick", "to": "filling", "guard": below("level", 89),
         "effect": add("level", 10)},
        {"from": "filling", "event": "tick", "to": "full", "guard": above("level", 90)},
        {"from": "filling", "event": "stop", "to": "idle"},
        {"from": "full", "event": "tick", "to": "full", "guard": above("level", 51),
         "effect": add("level", -1)},
        {"from": "full", "event": "tick", "to": "filling", "guard": below("level", 50)},
    ],
}


def draft(change):
    """A copy of the controller with one guard changed: ``change`` is (transition, guard)."""
    m = copy.deepcopy(TANK)
    t, guard = change
    m["transitions"][t]["guard"] = guard
    return m


#: Filling stops at a level of at least 89, while it continues up to 89.
OVERLAP = draft((5, above("level", 89)))
#: The full tank resumes filling at 49 or below: nothing is enabled at 50.
GAP = draft((8, below("level", 49)))

GOOD = {"state_machine_tank": state_machine_certificate(TANK, name="tank controller")}
BAD = {
    "state_machine_tank_overlap": state_machine_certificate(
        OVERLAP, claims=["deterministic"], strict=False, name="tank controller, overlap"),
    "state_machine_tank_gap": state_machine_certificate(
        GAP, claims=["no-deadlock"], strict=False, name="tank controller, gap"),
}


def main() -> int:
    for m, claims, err in ((OVERLAP, ["deterministic"], NotDeterministic),
                           (GAP, ["no-deadlock"], Deadlock)):
        try:
            state_machine_certificate(m, claims=claims)
        except err as e:
            print(f"producer: {e}")
    runs = GOOD["state_machine_tank"]["runs"]
    print(f"runs: {len(runs)} steps reach the {len(TANK['states'])} states\n")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:42s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
