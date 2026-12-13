#!/usr/bin/env python3
"""Certify three environmental claims. All data are invented.

1. **Chimney**: 100 g/s of a pollutant, wind 5 m/s, spreads 80 m and 40 m at the distance of
   interest, effective height 100 m: at most 100 µg/m³ on the ground (a limit standing for the
   value of the regulation that applies).
2. **Landfill**: 2 million m³ at 0.8 t/m³, 50000 t of waste a year, 30% recycled: it lasts at
   least 40 years.
3. **Solar panel**: 3000 kWh to make, 1500 kWh a year, 25 years of life: it pays back its
   energy within 3 years and returns at least 10 times what it cost.

Cases:
* ``chimney``, ``landfill``, ``solar_panel``: certified;
* ``chimney_short`` (tampered): effective height 60 m: refused;
* ``landfill_no_recycling`` (tampered): nothing recycled: refused, with the share that would
  be needed;
* ``solar_return_15`` (tampered): 15 times claimed: refused.

Usage:
    python3 environment_checks.py            # build, check, print a summary
    python3 environment_checks.py --write    # also refresh examples/certificates/

Question: Is my chimney tall enough, how long does my landfill last, does my solar panel pay
    back its energy?
Topic: Environment and waste
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, energy_payback_certificate,
                         landfill_life_certificate, plume_ground_certificate)


def main() -> int:
    chimney = plume_ground_certificate(emission=100, wind=5, spread_y=80, spread_z=40,
                                       height=100, limit="0.0001")
    landfill = landfill_life_certificate(volume=2000000, density="0.8", waste=50000,
                                         recycled="0.3", min_years=40)
    solar = energy_payback_certificate(embodied=3000, yearly=1500, life=25, max_payback=3,
                                       min_return=10)
    good = {"chimney": chimney, "landfill": landfill, "solar_panel": solar}
    bad = {}
    c = copy.deepcopy(chimney)
    c["height"] = {"num": 60, "den": 1}
    bad["chimney_short"] = c
    c = copy.deepcopy(landfill)
    c["recycled"] = {"num": 0, "den": 1}
    bad["landfill_no_recycling"] = c
    c = copy.deepcopy(solar)
    c["minReturn"] = {"num": 15, "den": 1}
    bad["solar_return_15"] = c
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
                (out / f"{prefix}_environment_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
