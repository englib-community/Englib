#!/usr/bin/env python3
"""Certify four fluid claims. All data are invented, or rounded from textbook values.

1. **Morning air**: cooling 6.5 K per km with height, g = 9.81 m/s², cp = 1005 J/(kg·K): stable.
2. **Lab chip**: 10 kPa across 10 mm of a 50 µm radius channel of water (1 mPa·s): at least
   2.4 × 10⁻⁹ m³/s.
3. **Drip line**: 10 Pa/m along a 5 mm radius pipe of water: at least 2.4 × 10⁻⁶ m³/s.
4. **Plume model**: 2 m/s on 5 cm cells with 10 ms steps: no new highs or lows.

Cases:
* ``air``, ``chip``, ``drip``, ``plume``: certified;
* ``air_unstable`` (tampered): cooling 12 K per km: refused;
* ``chip_narrow`` (tampered): 45 µm: refused;
* ``drip_weak`` (tampered): 9 Pa/m: refused;
* ``plume_big_step`` (tampered): 30 ms steps: refused, with the largest step.

Usage:
    python3 channel_checks.py            # build, check, print a summary
    python3 channel_checks.py --write    # also refresh examples/certificates/

Question: Is the air stable, how much flows through my channel or pipe, is my time step small
    enough?
Topic: Pipes, pumps, tanks and water
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, lapse_stability_certificate,
                         microchannel_flow_certificate, poiseuille_flow_certificate,
                         upwind_courant_certificate)


def main() -> int:
    air = lapse_stability_certificate(lapse="0.0065", gravity="9.81", heat_capacity=1005)
    chip = microchannel_flow_certificate(pressure=10000, viscosity="0.001", length="0.01",
                                         radius="0.00005", min_flow="0.0000000024")
    drip = poiseuille_flow_certificate(gradient=10, viscosity="0.001", radius="0.005",
                                       min_flow="0.0000024")
    plume = upwind_courant_certificate(speed=2, time_step="0.01", cell_size="0.05")
    good = {"air": air, "chip": chip, "drip": drip, "plume": plume}
    bad = {}
    c = copy.deepcopy(air)
    c["lapse"] = {"num": 12, "den": 1000}
    bad["air_unstable"] = c
    c = copy.deepcopy(chip)
    c["radius"] = {"num": 45, "den": 1000000}
    bad["chip_narrow"] = c
    c = copy.deepcopy(drip)
    c["gradient"] = {"num": 9, "den": 1}
    bad["drip_weak"] = c
    c = copy.deepcopy(plume)
    c["timeStep"] = {"num": 3, "den": 100}
    bad["plume_big_step"] = c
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
                (out / f"{prefix}_channel_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
