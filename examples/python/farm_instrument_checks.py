#!/usr/bin/env python3
"""Certify three claims about farm equipment and instruments. All data are invented.

1. **Grain dryer**: 10 t of grain dried from 25% to 14% moisture (wet basis) loses at most
   1300 kg of water.
2. **Strain gauge bridge**: 5 V on a bridge of 350 Ω arms with one gauge at 350.7 Ω: the output
   is between 2.4 and 2.6 mV.
3. **Grain silo**: grain of 8000 N/m³ with a Janssen coefficient of 0.3 per m: at most 26 kPa down
   to 10 m.

Cases:
* ``dryer``, ``bridge``, ``silo``: certified;
* ``dryer_wet_grain`` (tampered): harvested at 30%: refused;
* ``bridge_unbalanced`` (tampered): the gauge at 352 Ω: refused;
* ``silo_tight_claim`` (tampered): at most 20 kPa claimed: refused.

Usage:
    python3 farm_instrument_checks.py            # build, check, print a summary
    python3 farm_instrument_checks.py --write    # also refresh examples/certificates/

Question: How much water does my dryer remove, what does my bridge read, how hard does grain
    push on my silo?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, drying_water_certificate, silo_pressure_certificate,
                         wheatstone_bridge_certificate)


def main() -> int:
    dryer = drying_water_certificate(mass=10000, moisture_in="0.25", moisture_out="0.14",
                                     max_water=1300)
    bridge = wheatstone_bridge_certificate(supply=5, r1="350.7", r2=350, r3=350, r4=350,
                                           min_output="0.0024", max_output="0.0026")
    silo = silo_pressure_certificate(weight=8000, friction="0.3", depth=10, max_pressure=26000)
    good = {"dryer": dryer, "bridge": bridge, "silo": silo}
    bad = {}
    c = copy.deepcopy(dryer)
    c["moistureIn"] = {"num": 3, "den": 10}
    bad["dryer_wet_grain"] = c
    c = copy.deepcopy(bridge)
    c["r1"] = {"num": 352, "den": 1}
    bad["bridge_unbalanced"] = c
    c = copy.deepcopy(silo)
    c["maxPressure"] = {"num": 20000, "den": 1}
    bad["silo_tight_claim"] = c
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
