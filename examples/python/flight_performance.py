#!/usr/bin/env python3
"""Certify three flight performance claims. All data are invented.

1. **Aircraft range** (Breguet): an airliner cruising at 230 m/s with a lift-to-drag ratio of
   17 and a fuel consumption of 1.6e-4 per second, burning from 700 kN to 560 kN, flies at
   least 5400 km.
2. **Orbit transfer** (Hohmann): from a round orbit of radius 6800 km to one of 42000 km around
   a planet with gravity parameter 4e14 m³/s² (about the Earth's), the two pushes add up to at
   most 3.85 km/s, the push left in the tanks.
3. **Skin heating**: at Mach 2.2 in air at 220 K, the air stopped on the nose reaches at most
   450 K, the limit chosen for the skin.

Cases:
* ``range``, ``transfer``, ``heating``: certified;
* ``range_too_far`` (tampered): 6000 km claimed: refused, with the range shown;
* ``transfer_short_budget`` (tampered): 3.8 km/s left: refused;
* ``heating_mach3`` (tampered): Mach 3: refused, with the temperature reached.

Usage:
    python3 flight_performance.py            # build, check, print a summary
    python3 flight_performance.py --write    # also refresh examples/certificates/

Question: Can my aircraft fly that far, my spacecraft reach that orbit, my skin take the heat?
Topic: Aircraft and satellites
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, breguet_range_certificate, check,
                         orbit_transfer_certificate, stagnation_temperature_certificate)


def main() -> int:
    rng = breguet_range_certificate(speed=230, fuel_consumption="0.00016", lift_to_drag=17,
                                    start_weight=700000, end_weight=560000, min_range=5400000)
    transfer = orbit_transfer_certificate(mu=400000000000000, r1=6800000, r2=42000000,
                                          budget=3850)
    heating = stagnation_temperature_certificate(air_temperature=220, gamma="1.4", mach="2.2",
                                                 max_temperature=450)
    good = {"range": rng, "transfer": transfer, "heating": heating}
    bad = {}
    c = copy.deepcopy(rng)
    c["minRange"] = {"num": 6000000, "den": 1}
    bad["range_too_far"] = c
    c = copy.deepcopy(transfer)
    c["budget"] = {"num": 3800, "den": 1}
    bad["transfer_short_budget"] = c
    c = copy.deepcopy(heating)
    c["mach"] = {"num": 3, "den": 1}
    bad["heating_mach3"] = c
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:32s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_flight_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
