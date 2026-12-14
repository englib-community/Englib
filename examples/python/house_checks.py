#!/usr/bin/env python3
"""Certify four building claims. All data are invented.

1. **Rain tank**: 150 m² of roof, coefficient 0.8, 600 mm of rain a year: at least 60 m³.
2. **Water heater**: 150 kg a day heated by 45 K at 90% (specific heat 4186 J/(kg·K)): at most
   32 MJ a day.
3. **South window**: 4 m², g = 0.6, half shaded, 600 W/m²: at most 750 W.
4. **School extension**: 2 000 000 at index 100, now 112: within a 2 300 000 budget.

Cases:
* ``tank``, ``heater``, ``window``, ``extension``: certified;
* ``tank_small_roof`` (tampered): 120 m²: refused;
* ``heater_old`` (tampered): 85%: refused;
* ``window_unshaded`` (tampered): no shading: refused;
* ``extension_late`` (tampered): index 118: refused.

Usage:
    python3 house_checks.py            # build, check, print a summary
    python3 house_checks.py --write    # also refresh examples/certificates/

Question: Does my roof collect enough rain, how much energy for hot water, how much sun through my
    window, does my budget still hold?
Topic: Heating, buildings and comfort
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, cost_index_certificate, hot_water_certificate,
                         rain_harvest_certificate, solar_gain_certificate)


def main() -> int:
    tank = rain_harvest_certificate(coefficient="0.8", area=150, rainfall="0.6", demand=60)
    heater = hot_water_certificate(mass=150, heat=4186, rise=45, efficiency="0.9",
                                   max_energy=32000000)
    window = solar_gain_certificate(shading="0.5", transmittance="0.6", area=4, irradiance=600,
                                    max_gain=750)
    extension = cost_index_certificate(cost=2000000, index_from=100, index_to=112, budget=2300000)
    good = {"tank": tank, "heater": heater, "window": window, "extension": extension}
    bad = {}
    c = copy.deepcopy(tank)
    c["area"] = {"num": 120, "den": 1}
    bad["tank_small_roof"] = c
    c = copy.deepcopy(heater)
    c["efficiency"] = {"num": 85, "den": 100}
    bad["heater_old"] = c
    c = copy.deepcopy(window)
    c["shading"] = {"num": 1, "den": 1}
    bad["window_unshaded"] = c
    c = copy.deepcopy(extension)
    c["indexTo"] = {"num": 118, "den": 1}
    bad["extension_late"] = c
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
                (out / f"{prefix}_house_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
