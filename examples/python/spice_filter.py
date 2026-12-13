#!/usr/bin/env python3
"""Are the currents and voltages of these SPICE circuits within their limits?

Two linear circuits, read from SPICE netlists (LTspice style, with `Rser=` for the series
resistance of sources and capacitors):

* a voltage divider fed from 12 V, in DC: the output is 4 V;
* an RC low-pass filter (1 kΩ, 100 nF) fed with 1 V at 1 kHz: the output is about 0.85 V.

Proved: for every solution of each circuit (with its resistances and reactances), every current
and every node voltage stays within its limit.

Refused:
* the filter, with the output limited to 0.8 V: the output reaches about 0.85 V;
* the divider, with each part limited to 0.5 mA: the divider draws 0.8 mA.

The reader also refuses netlists it cannot handle, with the reason: a capacitor with no `Rser`
(the check needs a resistance in every branch), or a diode (not linear).

Reactances are rounded to fractions (pi to 15 digits); the proof is about the circuit with those
reactances. The parts and limits are made up for the example.

Usage:
    python3 spice_filter.py            # build, check, print a summary
    python3 spice_filter.py --write    # also refresh examples/certificates/

Topic: Electronics
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, spice_circuit_certificate

DIVIDER = """voltage divider
V1 in 0 DC 12 Rser=0.01
R1 in out 10k
R2 out 0 5k
.op
.end
"""
FILTER = """RC low-pass filter
V1 in 0 AC 1 Rser=0.01
R1 in out 1k
C1 out 0 100n Rser=0.1
.ac dec 10 10 100k
.end
"""


def divider(current_limit="1m"):
    """The divider's certificate (DC)."""
    from englib_cert.spice import spice_number
    return spice_circuit_certificate(DIVIDER, current_limit=spice_number(current_limit),
                                     voltage_limit=13)[0]


def low_pass(out_limit="0.9"):
    """The filter's certificate at 1 kHz."""
    from fractions import Fraction
    return spice_circuit_certificate(FILTER, analysis=("ac", 1000), current_limit="0.002",
                                     voltage_limit={"in": 1, "out": Fraction(out_limit),
                                                    "0": 0})[0]


GOOD = {"circuit_spice_divider": divider(), "circuit_spice_low_pass": low_pass()}
BAD = {"circuit_spice_low_pass_tight": low_pass("0.8"),
       "circuit_spice_divider_small_parts": divider("0.5m")}


def refused_by_reader():
    """Netlists the reader refuses, with its reasons."""
    no_rser = FILTER.replace(" Rser=0.1", "")
    diode = DIVIDER.replace("R2 out 0 5k", "D1 out 0 1N4148")
    for text in (no_rser, diode):
        try:
            spice_circuit_certificate(text, analysis=("ac", 1000), current_limit=1,
                                      voltage_limit=13)
            yield "(not refused!)"
        except ValueError as err:
            yield f"refused by the reader: {err}"


def main() -> int:
    for msg in refused_by_reader():
        print(msg)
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
