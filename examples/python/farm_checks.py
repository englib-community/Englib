#!/usr/bin/env python3
"""Certify five agricultural, instrumentation and bulk handling claims. All data are invented.

1. **Seed drill**: 3 m wide at 8 km/h, 75% field efficiency: at least 1.7 ha/h.
2. **Strain gauge**: factor 2, 120 Ω, change 0.0024 Ω: strain 10⁻⁵.
3. **Resistance thermometer**: 100 Ω, 0.00385 per K, reading 138.5 Ω: at least 100 K above the
   reference.
4. **Grain chute**: sine 0.6, cosine 0.8, wall friction 0.4: slides at least at 2 m/s².
5. **Plough**: 20 kN at 2.5 m/s with 70% tractive efficiency: within 75 kW.

Cases:
* ``drill``, ``gauge``, ``thermometer``, ``chute``, ``plough``: certified;
* ``drill_slow`` (tampered): 7 km/h: refused;
* ``gauge_misread`` (tampered): change 0.003 Ω: refused;
* ``thermometer_cool`` (tampered): 138 Ω: refused;
* ``chute_sticky`` (tampered): friction 0.55: refused;
* ``plough_wet`` (tampered): 60% efficiency: refused.

Usage:
    python3 farm_checks.py            # build, check, print a summary
    python3 farm_checks.py --write    # also refresh examples/certificates/

Question: How much field does my drill cover, what strain and temperature do my sensors read,
    does grain slide down my chute, is my tractor strong enough?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, chute_slide_certificate, drawbar_power_certificate,
                         field_capacity_certificate, rtd_temperature_certificate,
                         strain_gauge_certificate)


def main() -> int:
    drill = field_capacity_certificate(width=3, speed=8000, efficiency="0.75", min_rate=17000)
    gauge = strain_gauge_certificate(gauge_factor=2, resistance=120, change="0.0024",
                                     strain="0.00001")
    thermometer = rtd_temperature_certificate(reference=100, coefficient="0.00385",
                                              resistance="138.5", min_temperature=100)
    chute = chute_slide_certificate(gravity="9.81", sine="0.6", cosine="0.8", friction="0.4",
                                    min_accel=2)
    plough = drawbar_power_certificate(force=20000, speed="2.5", efficiency="0.7", power=75000)
    good = {"drill": drill, "gauge": gauge, "thermometer": thermometer, "chute": chute,
            "plough": plough}
    bad = {}
    c = copy.deepcopy(drill)
    c["speed"] = {"num": 7000, "den": 1}
    bad["drill_slow"] = c
    c = copy.deepcopy(gauge)
    c["change"] = {"num": 3, "den": 1000}
    bad["gauge_misread"] = c
    c = copy.deepcopy(thermometer)
    c["resistance"] = {"num": 138, "den": 1}
    bad["thermometer_cool"] = c
    c = copy.deepcopy(chute)
    c["friction"] = {"num": 55, "den": 100}
    bad["chute_sticky"] = c
    c = copy.deepcopy(plough)
    c["efficiency"] = {"num": 6, "den": 10}
    bad["plough_wet"] = c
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
                (out / f"{prefix}_farm_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
