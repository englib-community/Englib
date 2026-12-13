#!/usr/bin/env python3
"""Does the alarm counter of a pump controller always stay at 9 or below?

A design rule, as a model-driven tool would write it for the hardware of an infusion pump:
"the alarm count goes up by one at each occlusion, and stops at 9 (then the pump must be
serviced)". The circuit has 4 flip-flops for the count, which start at 0 after reset.

Proved for every input sequence, at every clock step after reset:
* the count is at most 9 (a property, proved by k-induction; Englib checks the SAT proofs);
* the count can reach 9 (a cover: an input sequence that gets there, checked by simulation).

Refused:
* a design with a bug: it stops at 15 instead of 9. Englib says at which clock step the count
  goes above 9, and with which inputs.

Usage:
    python3 logic_property_alarm_counter.py            # build, check, print a summary
    python3 logic_property_alarm_counter.py --write    # also refresh examples/certificates/

Topic: Logic circuits
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)

from englib_cert import ENGLIB_HOME, check, logic_property_certificate

LIMIT = 9      # the count stops here (the pump must then be serviced)
BITS = 4       # flip-flops of the count: enough for 0 to 15


def counter(stop):
    """The alarm counter: on `occlusion`, the count goes up by one unless it is already at
    `stop`. Outputs `at_most_9` and `at_9` for the checks."""
    gates = []

    def gate(op, ins, out=None):
        out = out or f"n{len(gates)}"
        gates.append({"id": f"g{len(gates)}", "type": op, "inputs": ins, "output": out})
        return out

    q = [f"count[{i}]" for i in range(BITS)]

    def equals(value):
        bits = [q[i] if (value >> i) & 1 else gate("not", [q[i]]) for i in range(BITS)]
        return gate("and", bits)

    stopped = equals(stop)
    carry = gate("and", ["occlusion", gate("not", [stopped])])      # add 1 to the count
    nxt = []
    for i in range(BITS):
        nxt.append(gate("xor", [q[i], carry]))
        carry = gate("and", [q[i], carry])
    # at most 9: not (count[3] and (count[2] or count[1]))  (that is 10 to 15)
    gate("not", [gate("and", [q[3], gate("or", [q[2], q[1]])])], "at_most_9")
    gate("buf", [equals(LIMIT)], "at_9")
    flops = [{"id": f"r{i}", "d": nxt[i], "q": q[i], "init": 0} for i in range(BITS)]
    return {"inputs": ["occlusion"], "outputs": q, "gates": gates, "flipFlops": flops}


def main() -> int:
    good = logic_property_certificate(counter(LIMIT), ["at_most_9"], covers=["at_9"],
                                      source="alarm counter that stops at 9")
    print(f"good design: proved by k-induction of depth {good['depth']}; the count reaches 9 "
          f"after {len(good['covers'][0]['steps'])} clock steps")
    # the bug: the counter stops at 15; reuse the good proof, which no longer fits
    bad = json.loads(json.dumps(good))
    bad["netlist"] = counter(2 ** BITS - 1)
    bad["source"] = "alarm counter with a bug: it stops at 15"
    results = check([good, bad])
    ok_all = results[0].ok and not results[1].ok
    print(f"good design: {results[0].verdict if results[0].ok else results[0].error}")
    print(f"(should fail) design with a bug: {results[1].error}")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        (out / "valid_logic_property_alarm_counter.json").write_text(
            json.dumps(good, indent=1) + "\n")
        (out / "invalid_logic_property_alarm_counter_stops_at_15.json").write_text(
            json.dumps(bad, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
