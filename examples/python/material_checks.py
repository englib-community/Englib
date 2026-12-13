#!/usr/bin/env python3
"""Certify three materials claims. All data are invented.

1. **Ceramic part**: 20 cm³ of a ceramic under 150 MPa, with Weibull constants from tests on
   1 cm³ samples (reference stress 300 MPa, modulus 10), holds with a chance of at least 98%.
2. **Plastic bracket**: under 5 MPa, with a creep modulus of 2000 MPa and a time constant of
   400 h (Kelvin–Voigt fit), the strain stays at most 0.25% for 1000 h.
3. **Carbon fibre composite**: 60% fibres (230 GPa) in epoxy (3.5 GPa): the modulus is between
   8.5 GPa (Reuss, across the fibres) and 140 GPa (Voigt, along them), whatever the layout.

Cases:
* ``ceramic``, ``bracket``, ``composite``: certified;
* ``ceramic_overloaded`` (tampered): 180 MPa: refused, with the chance shown;
* ``bracket_tight`` (tampered): 0.2% claimed: refused;
* ``composite_rule_of_mixtures`` (tampered): 100 GPa claimed for any direction: refused
  (only 8.55 GPa is sure across the fibres).

Usage:
    python3 material_checks.py            # build, check, print a summary
    python3 material_checks.py --write    # also refresh examples/certificates/

Question: Will my ceramic part break, my plastic part creep too far, my composite be stiff
    enough?
Topic: Materials, light and thin films
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, composite_modulus_certificate,
                         creep_strain_certificate, weibull_survival_certificate)


def main() -> int:
    ceramic = weibull_survival_certificate(reference_volume=1, reference_stress=300,
                                           weibull_modulus=10, volume=20, stress=150,
                                           min_survival="0.98")
    bracket = creep_strain_certificate(stress=5, modulus=2000, time_constant=400, time=1000,
                                       max_strain="0.0025")
    composite = composite_modulus_certificate(phases=[("0.6", 230), ("0.4", "3.5")],
                                              min_modulus="8.5", max_modulus=140)
    good = {"ceramic": ceramic, "bracket": bracket, "composite": composite}
    bad = {}
    c = copy.deepcopy(ceramic)
    c["stress"] = {"num": 180, "den": 1}
    bad["ceramic_overloaded"] = c
    c = copy.deepcopy(bracket)
    c["maxStrain"] = {"num": 2, "den": 1000}
    bad["bracket_tight"] = c
    c = copy.deepcopy(composite)
    c["minModulus"] = {"num": 100, "den": 1}
    bad["composite_rule_of_mixtures"] = c
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:38s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_materials_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
