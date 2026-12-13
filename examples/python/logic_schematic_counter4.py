#!/usr/bin/env python3
"""Does this Verilog design, after synthesis, do what its spec says?

`data/counter4.v` is a 4-bit counter with a synchronous reset and an enable, and an output `y`
chosen by `sel`. Yosys turned it into gates and flip-flops (`data/counter4_yosys.json`, real
Yosys output, with Yosys's source attributes removed). The reader turns the flip-flops with
reset and enable into plain D flip-flops with a multiplexer in front, and leaves the clock out.

The spec is a Python function: on each clock edge the count goes to 0 if `rst`, else up by 1
(modulo 16) if `en`; `y` is `q[3]` if `sel[1]`, else 1 if `sel[0]`, else `q[0]`.

Proved: one driver per net, no loop without a flip-flop, and the whole state table (4 inputs and
4 state bits: 256 rows, complete), so the synthesised netlist does exactly what the spec says.

Refused: the same netlist against a spec where the reset sets the count to 1.

With `--yosys` and the package `yowasp-yosys` installed, the netlist is first made again from
the Verilog.

Usage:
    python3 logic_schematic_counter4.py            # build, check, print a summary
    python3 logic_schematic_counter4.py --write    # also refresh examples/certificates/

Topic: Logic circuits
"""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, logic_schematic_from_yosys, logic_truth_table

DATA = Path(__file__).resolve().parent / "data"


def spec(reset_value=0):
    """The counter's spec, as a function of (inputs, state)."""
    def f(x, state):
        rst, en, sel0, sel1 = x
        q = sum(b << i for i, b in enumerate(state))
        y = state[3] if sel1 else (True if sel0 else state[0])
        nxt = reset_value if rst else (q + 1) % 16 if en else q
        bits = tuple(bool(nxt >> i & 1) for i in range(4))
        return tuple(state) + (y,), bits
    return f


def netlist():
    """The netlist: made again by Yosys when asked and possible, else the saved one."""
    if "--yosys" in sys.argv and shutil.which("yowasp-yosys"):
        with tempfile.TemporaryDirectory() as tmp:
            shutil.copy(DATA / "counter4.v", tmp)
            subprocess.run(["yowasp-yosys", "-q", "-p",
                            "read_verilog counter4.v; synth -top counter4 -flatten; "
                            "abc -g AND,NAND,OR,NOR,XOR,XNOR,MUX; opt_clean; "
                            "write_json counter4.json"], cwd=tmp, check=True)
            c = logic_schematic_from_yosys(Path(tmp) / "counter4.json")
    else:
        c = logic_schematic_from_yosys(DATA / "counter4_yosys.json")
    c["source"] = "counter4_yosys.json (Yosys JSON, module counter4), clock clk"
    return c


def main() -> int:
    c = netlist()
    print(f"inputs {c['inputs']}, outputs {c['outputs']}, {len(c['gates'])} gates, "
          f"{len(c['flipFlops'])} flip-flops")
    good = {"logic_schematic_counter4": logic_truth_table(c, spec())}
    bad = {"logic_schematic_counter4_wrong_spec": logic_truth_table(c, spec(1))}
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(should fail) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:55s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, group in (("valid", good), ("invalid", bad)):
            for name, cert in group.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(cert, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
