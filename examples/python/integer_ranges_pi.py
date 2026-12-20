#!/usr/bin/env python3
"""Can the integers of a fixed-point controller overflow? Does a table of integer cases cover
every input once? All computations and tables are invented.

A PI controller reads a 16-bit error and keeps its integral in a 32-bit state, saturated at
±1 000 000; each pass computes ``u = 12 · error + integral``, shifts it right by 6 bits and
saturates it to the 16-bit command. The ``integer-ranges`` certificate proves that, for every
error, at every pass, no 32-bit value overflows and the command stays in ``int16``; the energy
term ``error · error`` is shown non-negative by splitting the error at 0. Two drafts are refused:
one computes the proportional term in 16 bits (the producer gives the error that overflows),
the other forgets to saturate the integral (its range is not an invariant: windup).

A fan controller chooses its speed from the temperature (whole degrees) and a mode. The
``integer-cases`` certificate proves that exactly one speed applies to every temperature and
mode; over the integers, ``t ≤ 30`` and ``t ≥ 31`` leave no gap. A draft where ``high`` starts at
60 overlaps ``low`` and ``medium`` at 60.

Usage:
    python3 integer_ranges_pi.py            # build, check, print a summary
    python3 integer_ranges_pi.py --write    # also refresh examples/certificates/

Question: Can an integer overflow in a controller, or a table of cases leave an input out?
Topic: Control
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, CaseOverlap, Overflow, check, integer_cases_certificate,
                         integer_ranges_certificate)

#: Proportional and integral gains, and the shift of the output (invented).
KP, KI, SHIFT = 12, 3, 6
#: The saturation of the integral (invented).
LIMIT = 1_000_000

VARIABLES = [
    {"name": "error", "type": "int16"},
    {"name": "integral", "low": -LIMIT, "high": LIMIT, "next": "integral_next", "initial": 0},
]
NODES = [
    {"name": "p", "op": "mul", "args": ["error", KP], "type": "int32"},
    {"name": "increment", "op": "mul", "args": ["error", KI], "type": "int32"},
    {"name": "sum", "op": "add", "args": ["integral", "increment"], "type": "int32"},
    {"name": "integral_next", "op": "clamp", "args": ["sum", -LIMIT, LIMIT]},
    {"name": "u", "op": "add", "args": ["p", "integral"], "type": "int32"},
    {"name": "scaled", "op": "shr", "args": ["u", SHIFT], "type": "int32"},
    {"name": "command", "op": "clamp", "args": ["scaled", -32768, 32767], "type": "int16"},
    {"name": "energy", "op": "mul", "args": ["error", "error"], "type": "uint32"},
]


def draft(node, **change):
    """The nodes with one node changed."""
    nodes = copy.deepcopy(NODES)
    for n in nodes:
        if n["name"] == node:
            n.update(change)
    return nodes


#: The proportional term in 16 bits.
P16 = draft("p", type="int16")
#: The integral not saturated: its range is no longer an invariant.
WINDUP = draft("integral_next", op="add", args=["sum", 0])

MODE = {"name": "mode", "values": ["eco", "normal", "boost"]}
FAN_VARIABLES = [{"name": "temperature", "type": "int8"}, MODE]


def between(lo=None, hi=None, var="temperature"):
    c = {"variable": var}
    if lo is not None:
        c["low"] = lo
    if hi is not None:
        c["high"] = hi
    return c


FAN = [
    {"name": "off", "when": [between(hi=30)]},
    {"name": "low", "when": [between(31, 60), between("eco", "eco", "mode")]},
    {"name": "medium", "when": [between(31, 60), between("normal", "boost", "mode")]},
    {"name": "high", "when": [between(61, 90)]},
    {"name": "full", "when": [between(lo=91)]},
]
FAN_OVERLAP = copy.deepcopy(FAN)
FAN_OVERLAP[3]["when"] = [between(60, 90)]

GOOD = {
    "integer_ranges_pi": integer_ranges_certificate(VARIABLES, NODES, name="PI controller"),
    "integer_cases_fan": integer_cases_certificate(FAN_VARIABLES, FAN, name="fan speed"),
}
BAD = {
    "integer_ranges_pi_int16": integer_ranges_certificate(
        VARIABLES, P16, strict=False, name="PI controller, 16-bit product"),
    "integer_ranges_pi_windup": integer_ranges_certificate(
        VARIABLES, WINDUP, strict=False, name="PI controller, no saturation"),
    "integer_cases_fan_overlap": integer_cases_certificate(
        FAN_VARIABLES, FAN_OVERLAP, strict=False, name="fan speed, overlap"),
}


def main() -> int:
    for build in (lambda: integer_ranges_certificate(VARIABLES, P16),
                  lambda: integer_ranges_certificate(VARIABLES, WINDUP),
                  lambda: integer_cases_certificate(FAN_VARIABLES, FAN_OVERLAP)):
        try:
            build()
        except (Overflow, CaseOverlap) as e:
            print(f"producer: {e}")
    print()
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
