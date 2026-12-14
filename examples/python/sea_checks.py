#!/usr/bin/env python3
"""Certify four maritime claims. All data are invented.

1. **Passage**: 240 nautical miles at 12 knots with 1 knot of current behind: within 19 hours.
2. **Underwater vehicle**: 10 m³ displaced in water of 1025 kg/m³, 9800 kg without ballast:
   500 kg of ballast tanks are enough.
3. **Hovercraft**: 40 kN on a 20 m² cushion: at most 2500 Pa.
4. **Coaster**: 300 kN of resistance at 7.2 m/s, efficiencies 1.05, 0.6, 1.0 and 0.98: 3600 kW
   installed is enough.

Cases:
* ``passage``, ``vehicle``, ``hovercraft``, ``coaster``: certified;
* ``passage_against_current`` (tampered): 2 knots against: refused, with the speed needed;
* ``vehicle_light`` (tampered): 9400 kg without ballast: refused;
* ``hovercraft_small`` (tampered): 15 m²: refused;
* ``coaster_fouled`` (tampered): 330 kN: refused.

Usage:
    python3 sea_checks.py            # build, check, print a summary
    python3 sea_checks.py --write    # also refresh examples/certificates/

Question: Do I arrive on time, can my vehicle hover under water, does my cushion lift, is my
    engine big enough?
Topic: Ships
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, ballast_capacity_certificate,
                         brake_power_certificate, hover_cushion_certificate,
                         passage_time_certificate)


def main() -> int:
    passage = passage_time_certificate(distance=240, speed=12, current=1, max_time=19)
    vehicle = ballast_capacity_certificate(water_density=1025, volume=10, mass=9800,
                                           capacity=500)
    hovercraft = hover_cushion_certificate(weight=40000, area=20, max_pressure=2500)
    coaster = brake_power_certificate(resistance=300, speed="7.2", hull="1.05",
                                      open_water="0.6", rotative=1, shaft="0.98", installed=3600)
    good = {"passage": passage, "vehicle": vehicle, "hovercraft": hovercraft, "coaster": coaster}
    bad = {}
    c = copy.deepcopy(passage)
    c["current"] = {"num": -2, "den": 1}
    bad["passage_against_current"] = c
    c = copy.deepcopy(vehicle)
    c["mass"] = {"num": 9400, "den": 1}
    bad["vehicle_light"] = c
    c = copy.deepcopy(hovercraft)
    c["area"] = {"num": 15, "den": 1}
    bad["hovercraft_small"] = c
    c = copy.deepcopy(coaster)
    c["resistance"] = {"num": 330, "den": 1}
    bad["coaster_fouled"] = c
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
                (out / f"{prefix}_sea_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
