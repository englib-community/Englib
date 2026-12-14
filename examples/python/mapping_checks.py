#!/usr/bin/env python3
"""Certify four surveying and mapping claims. All data are invented.

1. **Map scale**: at 0.9 rad of latitude the Mercator scale factor is at most 1.61.
2. **Level sight**: 100 m sights, refraction 0.13, radius 6 371 km: correction at most 1 mm.
3. **Lighthouse**: from 32 m a point 20 km away is within the horizon.
4. **Survey flight**: 230 mm image, 100 mm lens, 2000 m high, photos every 1200 m: at least 60%
   overlap.

Cases:
* ``map``, ``sight``, ``lighthouse``, ``flight``: certified;
* ``map_north`` (tampered): 0.95 rad: refused;
* ``sight_long`` (tampered): 130 m sights: refused;
* ``lighthouse_low`` (tampered): 30 m: refused;
* ``flight_low`` (tampered): 1200 m high: refused.

Usage:
    python3 mapping_checks.py            # build, check, print a summary
    python3 mapping_checks.py --write    # also refresh examples/certificates/

Question: How much does my map stretch, how large is my levelling correction, how far can I see,
    do my photographs overlap?
Topic: Surveying and drawings
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, curvature_correction_certificate,
                         horizon_range_certificate, mercator_scale_certificate,
                         photo_overlap_certificate)


def main() -> int:
    map = mercator_scale_certificate(latitude="0.9", max_scale="1.61")
    sight = curvature_correction_certificate(refraction="0.13", distance=100, radius=6371000,
                                             max_correction="0.001")
    lighthouse = horizon_range_certificate(radius=6371000, height=32, distance=20000)
    flight = photo_overlap_certificate(base=1200, side=230, height=2000, focal=100,
                                       min_overlap="0.6")
    good = {"map": map, "sight": sight, "lighthouse": lighthouse, "flight": flight}
    bad = {}
    c = copy.deepcopy(map)
    c["latitude"] = {"num": 95, "den": 100}
    bad["map_north"] = c
    c = copy.deepcopy(sight)
    c["distance"] = {"num": 130, "den": 1}
    bad["sight_long"] = c
    c = copy.deepcopy(lighthouse)
    c["height"] = {"num": 30, "den": 1}
    bad["lighthouse_low"] = c
    c = copy.deepcopy(flight)
    c["height"] = {"num": 1200, "den": 1}
    bad["flight_low"] = c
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
                (out / f"{prefix}_mapping_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
