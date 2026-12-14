#!/usr/bin/env python3
"""Certify four maritime claims. All data are invented, for illustration only.

1. **Swell**: wave number 1/16 rad/m in deep water: crests between 12 and 13 m/s.
2. **Research submersible**: 300 m in sea water of 1025 kg/m³: within 3.1 MPa allowable.
3. **Coaster**: 500 t of fuel at 14 kn burning 1.5 t/h: at least 4500 nmi.
4. **Moored ferry**: 3000 m² of windage, coefficient 0.9, air 1.225 kg/m³, 25 m/s: at most
   1.1 MN.

Cases:
* ``swell``, ``submersible``, ``coaster``, ``ferry``: certified;
* ``swell_short`` (tampered): wave number 1/13: refused;
* ``submersible_deep`` (tampered): 320 m: refused;
* ``coaster_thirsty`` (tampered): 1.6 t/h: refused;
* ``ferry_gale`` (tampered): 27 m/s: refused.

Usage:
    python3 harbour_checks.py            # build, check, print a summary
    python3 harbour_checks.py --write    # also refresh examples/certificates/

Question: How fast do the waves travel, how deep may my submersible go, how far does my fuel
    take me, does my mooring hold in the wind?
Topic: Ships
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, dive_depth_certificate, fuel_range_certificate,
                         mooring_wind_certificate, wave_speed_certificate)


def main() -> int:
    swell = wave_speed_certificate(gravity="9.81", wave_number="1/16", low=12, high=13)
    submersible = dive_depth_certificate(density=1025, gravity="9.81", depth=300,
                                         allowable=3100000)
    coaster = fuel_range_certificate(speed=14, fuel=500, consumption="1.5", min_range=4500)
    ferry = mooring_wind_certificate(coefficient="0.9", density="1.225", area=3000, wind=25,
                                     capacity=1100000)
    good = {"swell": swell, "submersible": submersible, "coaster": coaster, "ferry": ferry}
    bad = {}
    c = copy.deepcopy(swell)
    c["waveNumber"] = {"num": 1, "den": 13}
    bad["swell_short"] = c
    c = copy.deepcopy(submersible)
    c["depth"] = {"num": 320, "den": 1}
    bad["submersible_deep"] = c
    c = copy.deepcopy(coaster)
    c["consumption"] = {"num": 16, "den": 10}
    bad["coaster_thirsty"] = c
    c = copy.deepcopy(ferry)
    c["wind"] = {"num": 27, "den": 1}
    bad["ferry_gale"] = c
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
                (out / f"{prefix}_harbour_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
