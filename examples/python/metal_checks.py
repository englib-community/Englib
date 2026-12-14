#!/usr/bin/env python3
"""Certify three mineral processing claims. All data are invented, for illustration only.

1. **Copper cell**: 30 kA for a day at 92% current efficiency (63.546 g/mol, 2 electrons, Faraday
   constant 96 485.33212 C/mol given as data): at least 780 kg.
2. **Leach residue**: three washes with twice the retained liquor: at most 4% left.
3. **Spoil heap**: tan φ = 0.6249, gradient 0.5317, 18 kN/m³, slip plane 3 m deep, dry: stands.

Cases:
* ``cell``, ``residue``, ``heap``: certified;
* ``cell_inefficient`` (tampered): 90%: refused;
* ``residue_less_water`` (tampered): 1.5 times the liquor: refused;
* ``heap_steep`` (tampered): gradient 0.7: refused.

Usage:
    python3 metal_checks.py            # build, check, print a summary
    python3 metal_checks.py --write    # also refresh examples/certificates/

Question: How much metal does my cell plate, is my residue washed, does my heap stand?
Topic: Chemical and food processes
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, dry_slope_certificate,
                         electrowinning_mass_certificate, wash_stages_certificate)


def main() -> int:
    cell = electrowinning_mass_certificate(efficiency="0.92", current=30000, time=86400,
                                           molar_mass="63.546", charge=2,
                                           faraday="96485.33212", min_mass=780000)
    residue = wash_stages_certificate(ratio=2, washes=3, max_left="0.04")
    heap = dry_slope_certificate(unit_weight=18, depth=3, friction="0.6249", gradient="0.5317")
    good = {"cell": cell, "residue": residue, "heap": heap}
    bad = {}
    c = copy.deepcopy(cell)
    c["efficiency"] = {"num": 9, "den": 10}
    bad["cell_inefficient"] = c
    c = copy.deepcopy(residue)
    c["ratio"] = {"num": 3, "den": 2}
    bad["residue_less_water"] = c
    c = copy.deepcopy(heap)
    c["gradient"] = {"num": 7, "den": 10}
    bad["heap_steep"] = c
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
                (out / f"{prefix}_metal_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
