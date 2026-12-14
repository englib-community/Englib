#!/usr/bin/env python3
"""Certify four electrical claims. All data are invented.

1. **Capacitor**: a dielectric of 3.5416 × 10⁻¹¹ F/m, 100 cm² of plate, 0.1 mm gap: at least
   3.5 nF.
2. **Fan motor**: 24 V, 0.5 ohm, 0.05 V·s/rad, 0.2 N·m: at least 400 rad/s.
3. **Bench supply**: 12 V behind 2 ohm into 4 ohm: at least 15 W.
4. **Feeder**: 0.5 ohm, 100 kW and 50 kvar received at 11 kV: at most 60 W lost.

Cases:
* ``capacitor``, ``fan``, ``bench``, ``feeder``: certified;
* ``capacitor_thick`` (tampered): 0.11 mm gap: refused;
* ``fan_loaded`` (tampered): 0.5 N·m: refused;
* ``bench_mismatched`` (tampered): a 10 ohm load: refused;
* ``feeder_low_voltage`` (tampered): 10 kV: refused.

Usage:
    python3 wiring_checks.py            # build, check, print a summary
    python3 wiring_checks.py --write    # also refresh examples/certificates/

Question: How much charge do my plates hold, how fast does my motor turn, how much power reaches my
    load, how much does my line lose?
Topic: Electrical power and wiring
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, dc_motor_speed_certificate, line_loss_certificate,
                         load_power_certificate, plate_capacitor_certificate)


def main() -> int:
    capacitor = plate_capacitor_certificate(permittivity="0.000000000035416", area="0.01",
                                            gap="0.0001", min_capacitance="0.0000000035")
    fan = dc_motor_speed_certificate(voltage=24, resistance="0.5", constant="0.05", torque="0.2",
                                     min_speed=400)
    bench = load_power_certificate(voltage=12, source=2, load=4, min_power=15)
    feeder = line_loss_certificate(resistance="0.5", active=100000, reactive=50000, voltage=11000,
                                   max_loss=60)
    good = {"capacitor": capacitor, "fan": fan, "bench": bench, "feeder": feeder}
    bad = {}
    c = copy.deepcopy(capacitor)
    c["gap"] = {"num": 11, "den": 100000}
    bad["capacitor_thick"] = c
    c = copy.deepcopy(fan)
    c["torque"] = {"num": 1, "den": 2}
    bad["fan_loaded"] = c
    c = copy.deepcopy(bench)
    c["load"] = {"num": 10, "den": 1}
    bad["bench_mismatched"] = c
    c = copy.deepcopy(feeder)
    c["voltage"] = {"num": 10000, "den": 1}
    bad["feeder_low_voltage"] = c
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
                (out / f"{prefix}_wiring_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
