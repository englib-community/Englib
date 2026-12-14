#!/usr/bin/env python3
"""Certify four environmental claims. All data are invented, for illustration only.

1. **City air**: background 20 µg/m³, 0.5 µg/(m²·s) over 10 km, wind 3 m/s, mixing height 500 m:
   at most 25 µg/m³.
2. **Lake**: 50 kg/day into 20 000 m³/day of outflow, decay 0.01 per day, 2 million m³: at most
   1.3 g/m³.
3. **Compost**: 100 kg of food waste (45% C, 3% N) with 100 kg of wood chips (50% C, 0.5% N):
   C:N between 25 and 35.
4. **Well water**: 0.001 mg/L, 2 L a day, 350 days a year for 30 years, 70 kg, averaged over
   25 550 days, slope factor 1.5: risk at most 2 × 10⁻⁵.

Cases:
* ``city``, ``lake``, ``compost``, ``well``: certified;
* ``city_inversion`` (tampered): mixing height 200 m: refused;
* ``lake_stable`` (tampered): decay 0.005 per day: refused;
* ``compost_woody`` (tampered): 300 kg of wood chips: refused;
* ``well_polluted`` (tampered): 0.002 mg/L: refused.

Usage:
    python3 pollution_checks.py            # build, check, print a summary
    python3 pollution_checks.py --write    # also refresh examples/certificates/

Question: How polluted is the city air, the lake, how good is my compost blend, what is the risk
    from my well?
Topic: Environment and waste
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, box_model_certificate, cancer_risk_certificate,
                         carbon_nitrogen_certificate, lake_balance_certificate)


def main() -> int:
    city = box_model_certificate(background=20, flux="0.5", length=10000, wind=3,
                                 mixing_height=500,
                                 max_concentration=25)
    lake = lake_balance_certificate(load=50000, outflow=20000, decay="0.01", volume=2000000,
                                    max_concentration="1.3")
    compost = carbon_nitrogen_certificate(mass1=100, carbon1="0.45", nitrogen1="0.03", mass2=100,
                                          carbon2="0.5", nitrogen2="0.005", low=25, high=35)
    well = cancer_risk_certificate(slope_factor="1.5", concentration="0.001", intake_rate=2,
                                   frequency=350, duration=30, body_weight=70, averaging=25550,
                                   max_risk="0.00002")
    good = {"city": city, "lake": lake, "compost": compost, "well": well}
    bad = {}
    c = copy.deepcopy(city)
    c["mixingHeight"] = {"num": 200, "den": 1}
    bad["city_inversion"] = c
    c = copy.deepcopy(lake)
    c["decay"] = {"num": 5, "den": 1000}
    bad["lake_stable"] = c
    c = copy.deepcopy(compost)
    c["mass2"] = {"num": 300, "den": 1}
    bad["compost_woody"] = c
    c = copy.deepcopy(well)
    c["concentration"] = {"num": 2, "den": 1000}
    bad["well_polluted"] = c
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
                (out / f"{prefix}_pollution_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
