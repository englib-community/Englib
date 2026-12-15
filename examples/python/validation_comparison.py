#!/usr/bin/env python3
"""Validation against one experiment, and a credibility assessment, in exact fractions.

A simulation of a wall heat flux is compared with one measurement (invented numbers, for
illustration). The validation uncertainty combines the numerical uncertainty (a grid convergence
index), the uncertainty from the inputs and the experimental uncertainty (ASME V&V 20-2009, as
quoted by Roache, J. Verif. Valid. Uncert. 2 (2017) 024501). Three cases:

* the model error is bounded by the requirement, though within the noise (Roache's case 2*);
* a larger discrepancy, well above the noise: E estimates the model error (case 1A);
* an experiment too uncertain to decide anything: refused, and the report says why.

Then the M&S capability of the same model is assessed with NASA-STD-7009B: five factors, each
against a threshold set by the project (invented levels).

Usage:
    python3 validation_comparison.py            # build, check, print a summary
    python3 validation_comparison.py --write    # also refresh examples/certificates/

Question: Is a model's error, seen through one experiment, within what the use allows?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, NASA_CAPABILITY_FACTORS, check,
                         nasa_credibility_certificate, validation_comparison,
                         validation_comparison_certificate)

#: Invented data (kW/m²): simulation, measurement, U_num, U_input, U_D; requirement 5 kW/m².
CASES = {
    "noise": (F("123.4"), F("121.0"), F("0.5"), F("0.8"), F("1.5")),
    "discrepancy": (F("123.4"), F("104.0"), F("0.5"), F("0.8"), F("1.5")),
    "uncertain": (F("123.4"), F("121.0"), F("0.5"), F("0.8"), F("6")),
}
REQUIRED = {"noise": F(5), "discrepancy": F(25), "uncertain": F(5)}


def comparison(name, rule="roache-2017-eq-4"):
    s, d, un, ui, ud = CASES[name]
    return validation_comparison_certificate(simulation=s, data=d, u_num=un, u_input=ui,
                                             u_data=ud, max_model_error=REQUIRED[name],
                                             rule=rule, quantity="wall heat flux",
                                             units="kW/m2")


CAPABILITY = dict(assessment="capability", application="wall heat flux model (invented)",
                  thresholds=[2, 2, 2, 2, 2],
                  evidence=[(2, "valid_grid_convergence_heun.json"),
                            (3, "valid_validation_comparison_heat_flux.json")])
GOOD = {"validation_comparison_heat_flux": comparison("noise"),
        "validation_comparison_discrepancy": comparison("discrepancy"),
        "nasa_credibility_capability": nasa_credibility_certificate(
            assessed=[2, 3, 2, 2, 3], **CAPABILITY)}
BAD = {"validation_comparison_uncertain": comparison("uncertain"),
       "nasa_credibility_gap": nasa_credibility_certificate(assessed=[2, 3, 1, 0, 3],
                                                           **CAPABILITY)}


def main() -> int:
    for name, (s, d, un, ui, ud) in CASES.items():
        v = validation_comparison(s, d, un, ui, ud)
        print(f"{name:12s} E = {v['E']:+.2f}, U_val = {v['U_val']:.3f}, "
              f"bound {v['bound']:.3f} kW/m2, case {v['case']}")
    print("factors:", "; ".join(NASA_CAPABILITY_FACTORS), "\n")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:48s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
