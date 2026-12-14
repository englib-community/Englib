#!/usr/bin/env python3
"""Certify four materials claims. All data are invented, or rounded from textbook values.

1. **Organic diode**: ε = 2.656 × 10⁻¹¹ F/m, μ = 10⁻⁸ m²/(V·s), 5 V across 100 nm: at least
   7000 A/m².
2. **Steel block**: E = 200 GPa, ν = 0.3, principal stresses 100, 50 and 0 MPa: strains at most
   5 × 10⁻⁴.
3. **Silicon wafer**: 10¹⁶ donors per cm³, 10¹⁰ intrinsic: at least 10¹⁶ electrons per cm³.
4. **Mild steel**: σ₀ = 70 MPa, k = 0.74 MPa·√m, grains of 25 µm: yields at least at 210 MPa.

Cases:
* ``diode``, ``block``, ``wafer``, ``steel``: certified;
* ``diode_thick`` (tampered): 120 nm: refused;
* ``block_loaded`` (tampered): 150 MPa: refused;
* ``wafer_light`` (tampered): 9 × 10¹⁵ donors: refused;
* ``steel_coarse`` (tampered): grains of 50 µm: refused.

Usage:
    python3 film_checks.py            # build, check, print a summary
    python3 film_checks.py --write    # also refresh examples/certificates/

Question: How much current does my film carry, how much does my block strain, how many electrons
    in my wafer, how strong is my steel?
Topic: Materials, light and thin films
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, carrier_density_certificate,
                         elastic_strain_certificate, hall_petch_certificate,
                         space_charge_certificate)


def main() -> int:
    diode = space_charge_certificate(permittivity="0.00000000002656", mobility="0.00000001",
                                     voltage=5, thickness="0.0000001", min_current=7000)
    block = elastic_strain_certificate(modulus=200000, poisson="0.3", stress1=100, stress2=50,
                                       stress3=0, max_strain="0.0005")
    wafer = carrier_density_certificate(doping=10**16, intrinsic=10**10, min_electrons=10**16)
    steel = hall_petch_certificate(friction=70, coefficient="0.74", grain="0.000025",
                                   min_yield=210)
    good = {"diode": diode, "block": block, "wafer": wafer, "steel": steel}
    bad = {}
    c = copy.deepcopy(diode)
    c["thickness"] = {"num": 12, "den": 100000000}
    bad["diode_thick"] = c
    c = copy.deepcopy(block)
    c["stress1"] = {"num": 150, "den": 1}
    bad["block_loaded"] = c
    c = copy.deepcopy(wafer)
    c["doping"] = {"num": 9000000000000000, "den": 1}
    bad["wafer_light"] = c
    c = copy.deepcopy(steel)
    c["grain"] = {"num": 5, "den": 100000}
    bad["steel_coarse"] = c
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
                (out / f"{prefix}_film_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
