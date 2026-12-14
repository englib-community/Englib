#!/usr/bin/env python3
"""Certify four materials claims. All data are invented, or rounded from textbook values.

1. **Laser diode**: In₀.₅₃Ga₀.₄₇As (lattice constants 5.6533 Å for GaAs, 6.0583 Å for InAs) on
   InP (5.8687 Å): matched within 0.001 Å.
2. **Floorboard**: 200 mm wide, 8% total tangential shrinkage, fibre saturation at 28%, drying
   from 35% to 12%: at most 9.2 mm of shrinkage.
3. **Wearable trace**: 10 ohm, stretched up to 1.3 times: at most 17 ohm.
4. **Piezo stack**: 100 layers of 500 pm/V at 100 V: at least 5 µm of stroke.

Cases:
* ``laser``, ``floorboard``, ``trace``, ``stack``: certified;
* ``laser_indium_rich`` (tampered): 60% indium: refused, with the composition that matches;
* ``floorboard_dry`` (tampered): dried to 8%: refused;
* ``trace_overstretched`` (tampered): 1.5 times: refused;
* ``stack_low_voltage`` (tampered): 80 V: refused, with the layers needed.

Usage:
    python3 solid_checks.py            # build, check, print a summary
    python3 solid_checks.py --write    # also refresh examples/certificates/

Question: Does my alloy match the substrate, how much does my board shrink, does my trace still
    conduct, how far does my stack move?
Topic: Materials, light and thin films
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, lattice_match_certificate, piezo_stroke_certificate,
                         stretch_resistance_certificate, wood_shrinkage_certificate)


def main() -> int:
    laser = lattice_match_certificate(lattice_a="5.6533", lattice_b="6.0583", composition="0.53",
                                      substrate="5.8687", tolerance="0.001")
    floorboard = wood_shrinkage_certificate(size=200, total_shrinkage="0.08",
                                            fibre_saturation="0.28", moisture_from="0.35",
                                            moisture_to="0.12", max_shrinkage="9.2")
    trace = stretch_resistance_certificate(resistance=10, stretch="1.3", max_resistance=17)
    stack = piezo_stroke_certificate(layers=100, coefficient="0.0000000005", voltage=100,
                                     min_stroke="0.000005")
    good = {"laser": laser, "floorboard": floorboard, "trace": trace, "stack": stack}
    bad = {}
    c = copy.deepcopy(laser)
    c["composition"] = {"num": 6, "den": 10}
    bad["laser_indium_rich"] = c
    c = copy.deepcopy(floorboard)
    c["moistureTo"] = {"num": 8, "den": 100}
    bad["floorboard_dry"] = c
    c = copy.deepcopy(trace)
    c["stretch"] = {"num": 3, "den": 2}
    bad["trace_overstretched"] = c
    c = copy.deepcopy(stack)
    c["voltage"] = {"num": 80, "den": 1}
    bad["stack_low_voltage"] = c
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:34s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_solid_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
