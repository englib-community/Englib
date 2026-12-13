#!/usr/bin/env python3
"""Is this logic schematic sound, and does it do what its truth table says?

Two schematics, as netlists exported from the schematic editor:

* a full adder: two XOR gates, two AND gates and an OR gate. Its truth table (all 8 rows) is
  made from the Python function a + b + carry-in;
* a 2-bit counter with an enable input: two D flip-flops, two XOR gates and an AND gate. Its
  state table (all 16 rows) is made from "add the enable to the count, modulo 4".

Proved: every net has exactly one driver, every loop passes through a flip-flop, no net feeds
more than the fan-out limit, and every row of the table holds. The tables list every input and
state, so each schematic does exactly what its table says. For the counter, with the longest
gate delays from the data sheets, every flip-flop input settles before the set-up time of the
next clock edge, and with the shortest delays none changes within the hold time after it.

Refused, each with the reason an engineer would give:
* the carry built with an AND gate where an OR gate is needed: the table fails (row and
  outputs named);
* two gate outputs wired to the same net: two drivers;
* a gate input wired to a net with a typo in its name: a floating input;
* an SR latch made of two cross-coupled NAND gates, with no flip-flop: a combinational loop
  (this check does not accept asynchronous latches);
* a fan-out limit of 1: input A feeds two gates;
* the counter at 20 MHz (period 50 ns): the path Q0 → AND → XOR → D1 takes 50 ns, plus 10 ns
  of set-up time: too slow for that clock;
* the counter with flip-flops that need a hold time of 6 ns: the input EN can change 2 ns
  after the clock edge and reach D0 through one XOR gate 3 ns later, at 5 ns. That is too
  early.

A third certificate is read from a netlist in the JSON format of Yosys (`write_json`). The
netlist below was written by hand in that format for this example; it is not Yosys output.

The fan-out limit (10) and the delays are made up for the example; take them from the data
sheets of the logic family. This says nothing about the timing or the safety of a real
circuit.

Usage:
    python3 logic_schematic_adder.py            # build, check, print a summary
    python3 logic_schematic_adder.py --write    # also refresh examples/certificates/

Topic: Logic circuits
"""

from __future__ import annotations

import json
import sys
import tempfile
from pathlib import Path

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, logic_schematic_certificate,
                         logic_schematic_from_yosys, logic_truth_table)

ADDER = [("U1A", "xor", ["A", "B"], "P"), ("U1B", "xor", ["P", "CIN"], "S"),
         ("U2A", "and", ["A", "B"], "G"), ("U2B", "and", ["P", "CIN"], "T"),
         ("U3A", "or", ["G", "T"], "COUT")]


def add(x, _state):
    """What a full adder should do: S and COUT of A + B + CIN."""
    total = sum(x)
    return (total % 2 == 1, total >= 2), ()


def adder(gates=ADDER, max_fanout=10, table=True):
    """The full adder's certificate, with its whole truth table."""
    c = logic_schematic_certificate(inputs=["A", "B", "CIN"], outputs=["S", "COUT"],
                                    gates=gates, max_fanout=max_fanout)
    return logic_truth_table(c, add) if table else c


def count(x, state):
    """What the counter should do: the count (Q1 Q0) goes up by EN, modulo 4."""
    (en,) = x
    q0, q1 = state
    n = (q0 + 2 * q1 + en) % 4
    return (bool(n & 1), bool(n & 2)), (bool(n & 1), bool(n & 2))


# Timing in ns, made up for the example (take them from the data sheets): a 10 MHz clock.
TIMING = {"unit": "ns", "period": 100, "setup": 10, "clockToQ": 15, "inputDelay": 10,
          "gateDelays": {"xor": 20, "and": 15}, "hold": 5, "clockToQMin": 4,
          "inputDelayMin": 2, "gateMinDelays": {"xor": 3, "and": 2}}


def counter(timing=TIMING):
    """The counter's certificate, with its whole state table and its timing."""
    return logic_truth_table(logic_schematic_certificate(
        inputs=["EN"], outputs=["D0", "D1"],
        gates=[("U4A", "xor", ["Q0", "EN"], "D0"), ("U5A", "and", ["Q0", "EN"], "C0"),
               ("U4B", "xor", ["Q1", "C0"], "D1")],
        flip_flops=[("U6A", "D0", "Q0"), ("U6B", "D1", "Q1")], max_fanout=10,
        timing=timing), count)


COUNTER = counter()


def swap(gates, gid, new):
    """The gates with ``gid`` replaced by ``new``."""
    return [new if g[0] == gid else g for g in gates]




def _cell(t, **con):
    """A Yosys gate cell."""
    return {"type": t, "port_directions": {k: "output" if k == "Y" else "input" for k in con},
            "connections": con}


# The full adder in the Yosys JSON format: nets are numbers, gates are cells.
YOSYS_NETLIST = {"modules": {"full_adder": {
    "ports": {"a": {"direction": "input", "bits": [2]}, "b": {"direction": "input", "bits": [3]},
              "cin": {"direction": "input", "bits": [4]},
              "s": {"direction": "output", "bits": [5]},
              "cout": {"direction": "output", "bits": [6]}},
    "cells": {"$abc$1": _cell("$_XOR_", A=[2], B=[3], Y=[7]),
              "$abc$2": _cell("$_XOR_", A=[7], B=[4], Y=[5]),
              "$abc$3": _cell("$_AND_", A=[2], B=[3], Y=[8]),
              "$abc$4": _cell("$_AND_", A=[7], B=[4], Y=[9]),
              "$abc$5": _cell("$_OR_", A=[8], B=[9], Y=[6])}}}}


def from_yosys():
    """The certificate read back from the Yosys netlist, with the adder's truth table."""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "full_adder.json"
        path.write_text(json.dumps(YOSYS_NETLIST))
        c = logic_schematic_from_yosys(path, max_fanout=10)
    c["source"] = "full_adder.json (Yosys JSON, module full_adder)"
    return logic_truth_table(c, add)


GOOD = {"logic_schematic_full_adder": adder(), "logic_schematic_counter": COUNTER,
        "logic_schematic_full_adder_yosys": from_yosys()}
BAD = {
    "logic_schematic_full_adder_wrong_carry": adder(swap(ADDER, "U3A",
                                                         ("U3A", "and", ["G", "T"], "COUT"))),
    "logic_schematic_full_adder_two_drivers": adder(swap(ADDER, "U2B",
                                                         ("U2B", "and", ["P", "CIN"], "G"))),
    "logic_schematic_full_adder_floating": adder(swap(ADDER, "U1B",
                                                      ("U1B", "xor", ["P", "CN"], "S"))),
    "logic_schematic_sr_latch": logic_schematic_certificate(
        inputs=["S_N", "R_N"], outputs=["Q", "Q_N"],
        gates=[("U7A", "nand", ["S_N", "Q_N"], "Q"), ("U7B", "nand", ["R_N", "Q"], "Q_N")]),
    "logic_schematic_full_adder_fanout": adder(max_fanout=1),
    "logic_schematic_counter_clock_too_fast": counter({**TIMING, "period": 50}),
    "logic_schematic_counter_hold": counter({**TIMING, "hold": 6}),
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
