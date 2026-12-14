#!/usr/bin/env python3
"""Certify four vehicle claims. All data are invented.

1. **First gear**: 300 N·m through an overall ratio of 12 at 90% efficiency on wheels of 0.32 m:
   at least 10 kN at the wheels.
2. **Bigger wheels**: 225/50 R17 (656.8 mm) in place of 205/55 R16 (631.9 mm): at 100 km/h shown,
   at most 105 km/h true.
3. **Diesel engine**: 210 g/kWh on a fuel of 42.7 MJ/kg: at least 40% efficient.
4. **Aluminium tie**: a 0.5 m tie of 10 MN/m stiffness weighs at most 0.1 kg.

Cases:
* ``first_gear``, ``wheels``, ``engine``, ``tie``: certified;
* ``top_gear`` (tampered): ratio 3: refused, with the ratio needed;
* ``wheels_tight`` (tampered): at most 103 km/h claimed: refused;
* ``engine_thirsty`` (tampered): 240 g/kWh: refused;
* ``tie_long`` (tampered): 0.6 m: refused.

Usage:
    python3 car_checks.py            # build, check, print a summary
    python3 car_checks.py --write    # also refresh examples/certificates/

Question: Enough pull in first gear, how wrong is my speedometer, how efficient is my engine?
Topic: Cars
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, engine_efficiency_certificate,
                         speedometer_error_certificate, stiff_tie_mass_certificate,
                         tractive_force_certificate)


def main() -> int:
    first_gear = tractive_force_certificate(torque=300, ratio=12, efficiency="0.9",
                                            wheel_radius="0.32", min_force=10000)
    wheels = speedometer_error_certificate(shown=100, original_diameter="631.9",
                                           fitted_diameter="656.8", max_true=105)
    engine = engine_efficiency_certificate(consumption=210, heating_value="42.7",
                                           min_efficiency="0.4")
    tie = stiff_tie_mass_certificate(density=2700, modulus=70000000000, stiffness=10000000,
                                     length="0.5", max_mass="0.1")
    good = {"first_gear": first_gear, "wheels": wheels, "engine": engine, "tie": tie}
    bad = {}
    c = copy.deepcopy(first_gear)
    c["ratio"] = {"num": 3, "den": 1}
    bad["top_gear"] = c
    c = copy.deepcopy(wheels)
    c["maxTrue"] = {"num": 103, "den": 1}
    bad["wheels_tight"] = c
    c = copy.deepcopy(engine)
    c["consumption"] = {"num": 240, "den": 1}
    bad["engine_thirsty"] = c
    c = copy.deepcopy(tie)
    c["length"] = {"num": 6, "den": 10}
    bad["tie_long"] = c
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
                (out / f"{prefix}_car_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
