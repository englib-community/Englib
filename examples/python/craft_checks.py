#!/usr/bin/env python3
"""Certify four aerospace claims. All data are invented.

1. **Trainer**: 100 m/s with a load factor of 2: turns within 600 m.
2. **Booster engine**: 250 kg/s at 3000 m/s, 70 kPa on 1 m² of exit, at sea level (101 325 Pa): at
   least 700 kN.
3. **Small satellite**: 500 W for 0.6 h, 40% depth of discharge, 95% efficiency, 1000 Wh: covered.
4. **Titanium tie**: 4430 kg/m³ and 600 MPa allowable, 2 m long, 50 kN: at most 0.8 kg.

Cases:
* ``trainer``, ``booster``, ``satellite``, ``tie``: certified;
* ``trainer_gentle`` (tampered): load factor 1.8: refused;
* ``booster_overexpanded`` (tampered): 40 kPa at the exit: refused;
* ``satellite_hungry`` (tampered): 700 W: refused;
* ``tie_weaker`` (tampered): 500 MPa allowable: refused.

Usage:
    python3 craft_checks.py            # build, check, print a summary
    python3 craft_checks.py --write    # also refresh examples/certificates/

Question: How tight can I turn, how much thrust at sea level, does my battery last the eclipse, how
    light is my tie?
Topic: Aircraft and satellites
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, eclipse_battery_certificate, light_tie_certificate,
                         rocket_thrust_certificate, turn_radius_certificate)


def main() -> int:
    trainer = turn_radius_certificate(speed=100, gravity="9.81", load_factor=2, max_radius=600)
    booster = rocket_thrust_certificate(mass_flow=250, exhaust_speed=3000, exit_pressure=70000,
                                        ambient_pressure=101325, exit_area=1, min_thrust=700000)
    satellite = eclipse_battery_certificate(power=500, eclipse="0.6", depth="0.4",
                                            efficiency="0.95", capacity=1000)
    tie = light_tie_certificate(density=4430, strength=600000000, length=2, force=50000,
                                max_mass="0.8")
    good = {"trainer": trainer, "booster": booster, "satellite": satellite, "tie": tie}
    bad = {}
    c = copy.deepcopy(trainer)
    c["loadFactor"] = {"num": 18, "den": 10}
    bad["trainer_gentle"] = c
    c = copy.deepcopy(booster)
    c["exitPressure"] = {"num": 40000, "den": 1}
    bad["booster_overexpanded"] = c
    c = copy.deepcopy(satellite)
    c["power"] = {"num": 700, "den": 1}
    bad["satellite_hungry"] = c
    c = copy.deepcopy(tie)
    c["strength"] = {"num": 500000000, "den": 1}
    bad["tie_weaker"] = c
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
                (out / f"{prefix}_craft_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
