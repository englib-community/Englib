#!/usr/bin/env python3
"""Certify two mineral resources claims. Data are invented or rounded, for illustration only.

1. **Copper ore**: 0.5% copper, processing 20 per tonne, 8000 per tonne of copper, 90% recovered:
   it pays.
2. **Zinc smelting**: ZnO reduced by carbon, ΔH = 350 kJ/mol and ΔS = 285 J/(mol·K) (rounded,
   illustrative values): runs at 1300 K.

Cases:
* ``copper``, ``zinc``: certified;
* ``copper_lean`` (tampered): 0.25% copper: refused, with the price needed;
* ``zinc_cold`` (tampered): 1150 K: refused, with the temperature needed.

Usage:
    python3 ore_checks.py            # build, check, print a summary
    python3 ore_checks.py --write    # also refresh examples/certificates/

Question: Does this rock pay, how hot must my furnace be?
Topic: Chemical and food processes
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, cutoff_grade_certificate, oxide_reduction_certificate)


def main() -> int:
    copper = cutoff_grade_certificate(cost=20, price=8000, recovery="0.9", grade="0.005")
    zinc = oxide_reduction_certificate(enthalpy=350000, entropy=285, temperature=1300)
    good = {"copper": copper, "zinc": zinc}
    bad = {}
    c = copy.deepcopy(copper)
    c["grade"] = {"num": 25, "den": 10000}
    bad["copper_lean"] = c
    c = copy.deepcopy(zinc)
    c["temperature"] = {"num": 1150, "den": 1}
    bad["zinc_cold"] = c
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
                (out / f"{prefix}_ore_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
