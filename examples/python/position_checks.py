#!/usr/bin/env python3
"""Certify four surveying claims. All data are invented.

1. **Trilateration**: stations at (0, 0), (100, 0) and (0, 100) m, squared distances 2500, 6500
   and 4500 m²: the point is (30, 40) and no other.
2. **Receiver clock**: a pseudorange 300 m longer than the known distance: a clock error of at
   most 2 µs (speed of light 299 792 458 m/s, the SI value).
3. **Map sheet**: 4 cm by 2 cm at 1:25 000: between 49 and 51 ha on the ground.
4. **Total station**: 150 m slope distance, 12.5 m height difference: between 149.47 and
   149.49 m horizontal.

Cases:
* ``trilateration``, ``receiver``, ``sheet``, ``total_station``: certified;
* ``trilateration_wrong`` (tampered): 4600 m² to C: refused;
* ``receiver_far`` (tampered): a pseudorange 800 km longer: refused;
* ``sheet_wrong_scale`` (tampered): 1:50 000: refused;
* ``total_station_steep`` (tampered): 15 m height difference: refused.

Usage:
    python3 position_checks.py            # build, check, print a summary
    python3 position_checks.py --write    # also refresh examples/certificates/

Question: Where am I from three distances, how wrong is my receiver clock, how big is this on the
    ground, what is the horizontal distance?
Topic: Surveying and drawings
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, clock_bias_certificate, map_area_certificate,
                         slope_reduction_certificate, trilateration_certificate)


def main() -> int:
    trilateration = trilateration_certificate(a_east=0, a_north=0, b_east=100, b_north=0,
                                              c_east=0, c_north=100, d_a=2500, d_b=6500,
                                              d_c=4500, x=30, y=40)
    receiver = clock_bias_certificate(pseudorange=20200300, distance=20200000,
                                      light_speed=299792458, max_bias="0.000002")
    sheet = map_area_certificate(scale=25000, map_length="0.04", map_width="0.02",
                                 min_area=490000, max_area=510000)
    total_station = slope_reduction_certificate(slope=150, height="12.5", low="149.47",
                                                high="149.49")
    good = {"trilateration": trilateration, "receiver": receiver, "sheet": sheet,
            "total_station": total_station}
    bad = {}
    c = copy.deepcopy(trilateration)
    c["dC"] = {"num": 4600, "den": 1}
    bad["trilateration_wrong"] = c
    c = copy.deepcopy(receiver)
    c["pseudorange"] = {"num": 21000000, "den": 1}
    bad["receiver_far"] = c
    c = copy.deepcopy(sheet)
    c["scale"] = {"num": 50000, "den": 1}
    bad["sheet_wrong_scale"] = c
    c = copy.deepcopy(total_station)
    c["height"] = {"num": 15, "den": 1}
    bad["total_station_steep"] = c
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
                (out / f"{prefix}_position_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
