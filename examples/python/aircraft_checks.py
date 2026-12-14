#!/usr/bin/env python3
"""Certify four aircraft and spaceflight claims. All data are invented.

1. **Glide**: from 1500 m with a glide ratio of 10, a field 12 km away is reached.
2. **Airspeed**: 120 m/s equivalent airspeed where the density is 0.9 kg/m³ is at most 150 m/s
   true airspeed (it is 140).
3. **Rocket stage**: exhaust speed 3000 m/s, 100 t at ignition and 30 t at burnout: at least
   3500 m/s gained.
4. **Escape**: 11 km/s at 400 km above the Earth escapes it.

Cases:
* ``glide``, ``airspeed``, ``stage``, ``escape``: certified;
* ``glide_far`` (tampered): a field 20 km away: refused, with the height needed;
* ``airspeed_high`` (tampered): density 0.6: refused;
* ``stage_heavy`` (tampered): 35 t at burnout: refused;
* ``escape_slow`` (tampered): 10 km/s: refused, with the escape speed.

Usage:
    python3 aircraft_checks.py            # build, check, print a summary
    python3 aircraft_checks.py --write    # also refresh examples/certificates/

Question: Can I glide there, how fast am I really flying, is my stage strong enough, do I escape?
Topic: Aircraft and satellites
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, escape_speed_certificate, glide_reach_certificate,
                         rocket_delta_v_certificate, true_airspeed_certificate)


def main() -> int:
    glide = glide_reach_certificate(height=1500, glide_ratio=10, distance=12000)
    airspeed = true_airspeed_certificate(eas=120, sea_level_density="1.225", density="0.9",
                                         max_true=150)
    stage = rocket_delta_v_certificate(exhaust_speed=3000, initial_mass=100000,
                                       final_mass=30000, delta_v=3500)
    escape = escape_speed_certificate(mu=398600441800000, radius=6771000, speed=11000)
    good = {"glide": glide, "airspeed": airspeed, "stage": stage, "escape": escape}
    bad = {}
    c = copy.deepcopy(glide)
    c["distance"] = {"num": 20000, "den": 1}
    bad["glide_far"] = c
    c = copy.deepcopy(airspeed)
    c["density"] = {"num": 6, "den": 10}
    bad["airspeed_high"] = c
    c = copy.deepcopy(stage)
    c["finalMass"] = {"num": 35000, "den": 1}
    bad["stage_heavy"] = c
    c = copy.deepcopy(escape)
    c["speed"] = {"num": 10000, "den": 1}
    bad["escape_slow"] = c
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
                (out / f"{prefix}_aircraft_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
