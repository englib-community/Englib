#!/usr/bin/env python3
"""Certify four claims on instruments and models. All data are invented.

1. **Pressure transmitter**: 4 mA reads 0 bar and 20 mA reads 10 bar: every current from 4 to
   20 mA gives 0 to 10 bar.
2. **Filter sand**: grains of 2650 kg/m³ at 40% porosity: a bulk density between 1550 and
   1650 kg/m³ and a void ratio at most 0.7.
3. **Thermometer**: time constant 5 s, at most 50 K off at the start: within 0.2 K after 30 s.
4. **Ship model**: 1:25 scale, 10 m/s full size: 2 m/s in the basin.

Cases:
* ``transmitter``, ``sand``, ``thermometer``, ``ship_model``: certified;
* ``transmitter_overrange`` (tampered): up to 22 mA: refused;
* ``sand_loose`` (tampered): 45% porosity: refused;
* ``thermometer_hasty`` (tampered): read after 20 s: refused;
* ``ship_model_fast`` (tampered): 2.5 m/s: refused.

Usage:
    python3 instrument_checks.py            # build, check, print a summary
    python3 instrument_checks.py --write    # also refresh examples/certificates/

Question: Is my calibration right over the span, how dense is my packing, when can I read my
    thermometer, how fast should my model run?
Topic: Reliability, risk and quality
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, calibration_line_certificate,
                         froude_model_certificate, instrument_lag_certificate,
                         packing_density_certificate)


def main() -> int:
    transmitter = calibration_line_certificate(raw1=4, value1=0, raw2=20, value2=10, raw_low=4,
                                               raw_high=20, low=0, high=10)
    sand = packing_density_certificate(solid_density=2650, porosity="0.4", min_bulk=1550,
                                       max_bulk=1650, max_void_ratio="0.7")
    thermometer = instrument_lag_certificate(time_constant=5, initial_error=50, time=30,
                                             tolerance="0.2")
    ship_model = froude_model_certificate(scale="0.04", full_speed=10, model_speed=2)
    good = {"transmitter": transmitter, "sand": sand, "thermometer": thermometer,
            "ship_model": ship_model}
    bad = {}
    c = copy.deepcopy(transmitter)
    c["rawHigh"] = {"num": 22, "den": 1}
    bad["transmitter_overrange"] = c
    c = copy.deepcopy(sand)
    c["porosity"] = {"num": 45, "den": 100}
    bad["sand_loose"] = c
    c = copy.deepcopy(thermometer)
    c["time"] = {"num": 20, "den": 1}
    bad["thermometer_hasty"] = c
    c = copy.deepcopy(ship_model)
    c["modelSpeed"] = {"num": 5, "den": 2}
    bad["ship_model_fast"] = c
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
                (out / f"{prefix}_instrument_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
