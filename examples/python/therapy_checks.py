#!/usr/bin/env python3
"""Certify four biomedical claims. All data are invented, for illustration only: they are not
clinical values.

1. **Dosing**: each dose raises the level by 10 mg/L, a quarter is left at the next dose: never
   above 15 mg/L.
2. **Hip stem**: an implant of 110 GPa and 1 cm² beside bone of 17 GPa and 4 cm²: the bone keeps at
   least 35% of the load.
3. **Femur**: 10 MPa on bone of 17 GPa: the strain is inside an illustrative band from 200 to 1500
   microstrain.
4. **Bioprinter**: an ink of 1 Pa·s at 1 µL/s through a 100 µm radius nozzle: at most 1300 Pa.

Cases:
* ``dosing``, ``stem``, ``femur``, ``printer``: certified;
* ``dosing_slow_clearance`` (tampered): 40% left: refused;
* ``stem_stiff`` (tampered): an implant of 200 GPa: refused;
* ``femur_overload`` (tampered): 30 MPa: refused;
* ``printer_narrow`` (tampered): a 90 µm nozzle: refused.

Usage:
    python3 therapy_checks.py            # build, check, print a summary
    python3 therapy_checks.py --write    # also refresh examples/certificates/

Question: Does my dosing accumulate too much, does my implant shield the bone, is the bone strained
    within its band, does my nozzle hurt the cells?
Topic: Biotechnology and health
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, bioprint_shear_certificate, bone_strain_certificate,
                         dose_accumulation_certificate, implant_share_certificate)


def main() -> int:
    dosing = dose_accumulation_certificate(rise=10, retained="0.25", max_peak=15)
    stem = implant_share_certificate(implant_modulus=110, implant_area=1, bone_modulus=17,
                                     bone_area=4, min_bone_share="0.35")
    femur = bone_strain_certificate(stress=10, modulus=17000, low="0.0002", high="0.0015")
    printer = bioprint_shear_certificate(viscosity=1, flow="0.000000001", radius="0.0001",
                                         max_shear=1300)
    good = {"dosing": dosing, "stem": stem, "femur": femur, "printer": printer}
    bad = {}
    c = copy.deepcopy(dosing)
    c["retained"] = {"num": 4, "den": 10}
    bad["dosing_slow_clearance"] = c
    c = copy.deepcopy(stem)
    c["implantModulus"] = {"num": 200, "den": 1}
    bad["stem_stiff"] = c
    c = copy.deepcopy(femur)
    c["stress"] = {"num": 30, "den": 1}
    bad["femur_overload"] = c
    c = copy.deepcopy(printer)
    c["radius"] = {"num": 9, "den": 100000}
    bad["printer_narrow"] = c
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
                (out / f"{prefix}_therapy_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
