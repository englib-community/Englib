#!/usr/bin/env python3
"""Does the generated controller behave as its model? All machines are invented.

A pedestrian crossing is modelled as a Mealy machine: on ``button`` it asks pedestrians to
wait, on each ``timer`` tick it moves through walk, flashing and back to cars. The code
generated from it has more states (it counts presses while pedestrians wait), yet no sequence of
inputs tells the two apart: the ``mealy-equivalence`` certificate gives the pairs of states that
correspond, and the checker proves the same outputs for every sequence.

The deployed version also handles a ``fault`` input that the model does not mention: it is not
equivalent to the model, but it conforms to it (the same outputs on every sequence the model
allows). A version with a bug, where pressing the button while pedestrians walk asks them to wait
again, differs: the producer finds the shortest sequence that shows it, and a certificate that
claims the machines equivalent anyway is refused with that sequence.

Usage:
    python3 mealy_crossing.py            # build, check, print a summary
    python3 mealy_crossing.py --write    # also refresh examples/certificates/

Question: Does a state machine give the same outputs as another for every sequence of inputs?
Topic: Control
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, MachinesDiffer, check, mealy_equivalence_certificate,
                         mealy_machine)

INPUTS = ["button", "timer", "fault"]
OUTPUTS = ["none", "wait", "walk", "flash", "dont_walk", "all_red"]

#: The model.
MODEL = mealy_machine("cars", {
    "cars": {"button": ("waiting", "wait"), "timer": ("cars", "none")},
    "waiting": {"button": ("waiting", "none"), "timer": ("walking", "walk")},
    "walking": {"button": ("walking", "none"), "timer": ("clearing", "flash")},
    "clearing": {"button": ("clearing", "none"), "timer": ("cars", "dont_walk")},
}, name="crossing model")


def generated(bug=False, fault=False):
    """The generated code as a machine: it counts presses while pedestrians wait (W1, W2)."""
    t = {
        "S0": {"button": ("W1", "wait"), "timer": ("S0", "none")},
        "W1": {"button": ("W2", "none"), "timer": ("S1", "walk")},
        "W2": {"button": ("W2", "none"), "timer": ("S1", "walk")},
        "S1": {"button": ("W1", "wait") if bug else ("S1", "none"), "timer": ("S2", "flash")},
        "S2": {"button": ("S2", "none"), "timer": ("S0", "dont_walk")},
    }
    if fault:
        t["F"] = {"button": ("F", "none"), "timer": ("F", "all_red")}
        for s in ("S0", "W1", "W2", "S1", "S2"):
            t[s]["fault"] = ("F", "all_red")
    name = "deployed code" if fault else "generated code" + (" (bug)" if bug else "")
    return mealy_machine("S0", t, name=name)


def forced(left, right):
    """A certificate claiming equivalence with every pair of states (false for the bug)."""
    return {"kind": "mealy-equivalence", "claim": "equivalent", "inputs": INPUTS,
            "outputs": OUTPUTS, "left": left, "right": right,
            "relation": [[a, b] for a in left["states"] for b in right["states"]],
            "name": "crossing model and generated code with a bug"}


GOOD = {
    "mealy_crossing_generated": mealy_equivalence_certificate(
        MODEL, generated(), INPUTS, OUTPUTS, name="crossing model and generated code"),
    "mealy_crossing_fault_conforms": mealy_equivalence_certificate(
        MODEL, generated(fault=True), INPUTS, OUTPUTS, claim="conforms",
        name="crossing model and deployed code with a fault input"),
}
BAD = {"mealy_crossing_bug": forced(MODEL, generated(bug=True))}


def main() -> int:
    for right, claim in ((generated(bug=True), "equivalent"),
                         (generated(fault=True), "equivalent")):
        try:
            mealy_equivalence_certificate(MODEL, right, INPUTS, OUTPUTS, claim=claim)
        except MachinesDiffer as e:
            print(f"{right['name']}: {e}")
    print(f"relation of the generated code: "
          f"{len(GOOD['mealy_crossing_generated']['relation'])} pairs\n")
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
