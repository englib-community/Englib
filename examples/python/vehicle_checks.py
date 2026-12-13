#!/usr/bin/env python3
"""Certify three claims about a car. All data are invented.

A 1800 kg electric car: rolling coefficient 0.01, drag ``q = ½ ρ C_d A`` = 0.3864 kg/m, gravity
9.81 m/s² (rolling resistance 176.58 N).

1. **Range**: 54 kWh delivered at the wheels gives at least 350 km at 108 km/h (30 m/s), and
   more at any lower steady speed.
2. **Curve**: a flat curve of 50 m radius at 18 m/s (64.8 km/h), tyre grip 0.8, track 1.6 m,
   centre of mass 0.55 m high: the tyres hold and the car does not tip.
3. **Top speed**: 60 kW at the wheels holds 180 km/h (50 m/s) on a level road.

Cases:
* ``range``, ``curve``, ``top_speed``: certified;
* ``range_optimistic`` (tampered): 400 km claimed: refused;
* ``curve_too_fast`` (tampered): 21 m/s: the tyres slide;
* ``tall_van`` (tampered): a van with a centre of mass 1.1 m high on a 1.4 m track, with
  grippy tyres (1.0): it would tip before it slides;
* ``top_speed_198`` (tampered): 55 m/s: refused.

Usage:
    python3 vehicle_checks.py            # build, check, print a summary
    python3 vehicle_checks.py --write    # also refresh examples/certificates/

Question: How far does my electric car go, can it take this curve, does it reach that speed?
Topic: Cars
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, cornering_certificate, ev_range_certificate,
                         road_power_certificate)

ROLLING_N = "176.58"   # 0.01 × 1800 kg × 9.81 m/s²
DRAG = "0.3864"        # kg/m


def main() -> int:
    rng = ev_range_certificate(energy=54 * 3600 * 1000, rolling=ROLLING_N, drag=DRAG,
                               speed=30, min_range=350000)
    curve = cornering_certificate(grip="0.8", gravity="9.81", radius=50, speed=18,
                                  track="1.6", centre_height="0.55")
    top = road_power_certificate(rolling="0.01", mass=1800, gravity="9.81", drag=DRAG,
                                 speed=50, power=60000)
    good = {"range": rng, "curve": curve, "top_speed": top}
    bad = {}
    c = copy.deepcopy(rng)
    c["minRange"] = {"num": 400000, "den": 1}
    bad["range_optimistic"] = c
    c = copy.deepcopy(curve)
    c["speed"] = {"num": 21, "den": 1}
    bad["curve_too_fast"] = c
    bad["tall_van"] = cornering_certificate(grip="1.0", gravity="9.81", radius=50, speed=18,
                                            track="1.4", centre_height="1.1")
    c = copy.deepcopy(top)
    c["speed"] = {"num": 55, "den": 1}
    bad["top_speed_198"] = c
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:30s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_vehicle_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
