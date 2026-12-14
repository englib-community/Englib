#!/usr/bin/env python3
"""Certify four automotive claims. All data are invented.

1. **SUV**: track 1.6 m, centre of mass 0.7 m high: no wheel lift below 11 m/s².
2. **Front end**: 15.6 m/s (56 km/h) into 0.6 m of crush: at most 210 m/s² on average.
3. **Regenerative stop**: 1800 kg from 25 m/s to rest at 60%: at least 330 kJ back.
4. **Fast charge**: 60 kWh at 50 kW and 90%: within 1.4 h.

Cases:
* ``suv``, ``front_end``, ``regen_stop``, ``fast_charge``: certified;
* ``suv_loaded_roof`` (tampered): centre of mass 0.75 m high: refused;
* ``front_end_short`` (tampered): 0.55 m of crush: refused;
* ``regen_stop_lossy`` (tampered): 55%: refused;
* ``fast_charge_slow`` (tampered): 40 kW: refused.

Usage:
    python3 road_checks.py            # build, check, print a summary
    python3 road_checks.py --write    # also refresh examples/certificates/

Question: When does my vehicle tip, how hard is the crash pulse, how much does braking give back,
    how long does it charge?
Topic: Cars
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, charge_time_certificate, crash_pulse_certificate,
                         regen_energy_certificate, rollover_threshold_certificate)


def main() -> int:
    suv = rollover_threshold_certificate(gravity="9.81", track="1.6", height="0.7",
                                         min_threshold=11)
    front_end = crash_pulse_certificate(speed="15.6", crush="0.6", max_deceleration=210)
    regen_stop = regen_energy_certificate(efficiency="0.6", mass=1800, from_speed=25, to_speed=0,
                                          min_energy=330000)
    fast_charge = charge_time_certificate(energy=60, power=50, efficiency="0.9", max_time="1.4")
    good = {"suv": suv, "front_end": front_end, "regen_stop": regen_stop,
            "fast_charge": fast_charge}
    bad = {}
    c = copy.deepcopy(suv)
    c["height"] = {"num": 75, "den": 100}
    bad["suv_loaded_roof"] = c
    c = copy.deepcopy(front_end)
    c["crush"] = {"num": 55, "den": 100}
    bad["front_end_short"] = c
    c = copy.deepcopy(regen_stop)
    c["efficiency"] = {"num": 55, "den": 100}
    bad["regen_stop_lossy"] = c
    c = copy.deepcopy(fast_charge)
    c["power"] = {"num": 40, "den": 1}
    bad["fast_charge_slow"] = c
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
                (out / f"{prefix}_road_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
