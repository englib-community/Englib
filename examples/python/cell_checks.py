#!/usr/bin/env python3
"""Certify four industrial biotechnology claims. All data are invented.

1. **Yeast**: μ_max 0.5 per hour, K_s 0.2 g/L, 1 g/L of sugar: at least 0.4 per hour of growth.
2. **Biosensor**: K_D 2 nM, 18 nM of analyte: at least 90% of the sites bound.
3. **Nanocarriers**: 12 mg of drug on 88 mg of carrier: at least 10% drug.
4. **Algae pond**: growth rate 0.2 per day, capacity 1000 kg: a harvest of 45 kg per day can go
   on.

Cases:
* ``yeast``, ``biosensor``, ``carriers``, ``pond``: certified;
* ``yeast_starved`` (tampered): 0.5 g/L: refused, with the concentration needed;
* ``biosensor_dilute`` (tampered): 10 nM: refused;
* ``carriers_light`` (tampered): 8 mg of drug: refused;
* ``pond_overharvest`` (tampered): 60 kg per day: refused.

Usage:
    python3 cell_checks.py            # build, check, print a summary
    python3 cell_checks.py --write    # also refresh examples/certificates/

Question: Do my cells grow fast enough, is my sensor bound, are my carriers loaded, can I keep
    harvesting?
Topic: Biotechnology and health
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, binding_fraction_certificate,
                         drug_loading_certificate, monod_growth_certificate,
                         sustainable_harvest_certificate)


def main() -> int:
    yeast = monod_growth_certificate(mu_max="0.5", half_saturation="0.2", substrate=1,
                                     min_rate="0.4")
    biosensor = binding_fraction_certificate(kd=2, concentration=18, min_bound="0.9")
    carriers = drug_loading_certificate(drug=12, carrier=88, min_content="0.1")
    pond = sustainable_harvest_certificate(rate="0.2", capacity=1000, harvest=45)
    good = {"yeast": yeast, "biosensor": biosensor, "carriers": carriers, "pond": pond}
    bad = {}
    c = copy.deepcopy(yeast)
    c["substrate"] = {"num": 1, "den": 2}
    bad["yeast_starved"] = c
    c = copy.deepcopy(biosensor)
    c["concentration"] = {"num": 10, "den": 1}
    bad["biosensor_dilute"] = c
    c = copy.deepcopy(carriers)
    c["drug"] = {"num": 8, "den": 1}
    bad["carriers_light"] = c
    c = copy.deepcopy(pond)
    c["harvest"] = {"num": 60, "den": 1}
    bad["pond_overharvest"] = c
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
                (out / f"{prefix}_cell_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
