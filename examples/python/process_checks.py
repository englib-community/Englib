#!/usr/bin/env python3
"""Certify four chemical process claims. All data are invented.

1. **Heated tank**: time constant 120 s: 6 minutes after a step at least 95% of the change is
   made.
2. **Gas burner**: methane (CH₄) with 2.3 mol of O₂ per mol: at least 1.1 times the oxygen
   needed.
3. **Capture**: a plant at 0.8 t/MWh capturing 90% for 25% of its output: at most 0.11 t per
   useful MWh.
4. **Drinking water**: stages removing 90%, 99% and 99.9%: at least 99.999% overall.

Cases:
* ``tank``, ``burner``, ``capture``, ``water``: certified;
* ``tank_early`` (tampered): 4 minutes: refused;
* ``burner_lean`` (tampered): 2.1 mol of O₂: refused, with the oxygen needed;
* ``capture_partial`` (tampered): 85% captured: refused;
* ``water_seven_logs`` (tampered): 99.99999% claimed: refused, with how much passes.

Usage:
    python3 process_checks.py            # build, check, print a summary
    python3 process_checks.py --write    # also refresh examples/certificates/

Question: Has my tank settled, does my burner get enough air, what does capture leave, how
    clean is my water?
Topic: Chemical and food processes
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, capture_intensity_certificate,
                         combustion_air_certificate, step_response_certificate,
                         treatment_train_certificate)


def main() -> int:
    tank = step_response_certificate(gain=2, step=5, time_constant=120, time=360,
                                     share="0.95")
    burner = combustion_air_certificate(carbon=1, hydrogen=4, oxygen_atoms=0, supplied="2.3",
                                        min_ratio="1.1")
    capture = capture_intensity_certificate(intensity="0.8", captured="0.9", penalty="0.25",
                                            max_intensity="0.11")
    water = treatment_train_certificate(removals=["0.9", "0.99", "0.999"],
                                        min_removal="0.99999")
    good = {"tank": tank, "burner": burner, "capture": capture, "water": water}
    bad = {}
    c = copy.deepcopy(tank)
    c["time"] = {"num": 240, "den": 1}
    bad["tank_early"] = c
    c = copy.deepcopy(burner)
    c["supplied"] = {"num": 21, "den": 10}
    bad["burner_lean"] = c
    c = copy.deepcopy(capture)
    c["captured"] = {"num": 85, "den": 100}
    bad["capture_partial"] = c
    c = copy.deepcopy(water)
    c["minRemoval"] = {"num": 9999999, "den": 10000000}
    bad["water_seven_logs"] = c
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
                (out / f"{prefix}_process_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
