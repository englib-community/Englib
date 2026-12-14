#!/usr/bin/env python3
"""Certify four chemical process claims. All data are invented.

1. **Cooled reactor**: feed at 300 K, coolant at 290 K, adiabatic rise 200 K, cooling number 2, 90%
   conversion: at most 360 K.
2. **Aeration tank**: 3000 m³ at 3 kg/m³, wasting 40 m³/day at 10 kg/m³, 10 000 m³/day at
   0.25 kg/m³: sludge age at least 15 days, ratio at most 0.3 per day.
3. **Pack**: 14 cells in series, 4 strings, 3.6 V and 3 Ah each, 10 A: at least 600 Wh and 1.2 h.
4. **Outfall**: 100 m³/h at 5 mg/L mixed with 400 m³/h at 0.5 mg/L: at most 1.5 mg/L.

Cases:
* ``reactor``, ``tank``, ``pack``, ``outfall``: certified;
* ``reactor_weak_cooling`` (tampered): cooling number 1: refused;
* ``tank_overwasted`` (tampered): wasting 80 m³/day: refused, with the waste flow needed;
* ``pack_heavy_load`` (tampered): 12 A: refused;
* ``outfall_rich`` (tampered): the first stream at 6 mg/L: refused.

Usage:
    python3 reactor_checks.py            # build, check, print a summary
    python3 reactor_checks.py --write    # also refresh examples/certificates/

Question: How hot does my reactor get, is my sludge old enough, how long does my pack last, is my
    discharge within its limit?
Topic: Chemical and food processes
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, battery_pack_certificate,
                         reactor_temperature_certificate, sludge_age_certificate,
                         stream_mix_certificate)


def main() -> int:
    reactor = reactor_temperature_certificate(feed_temperature=300, coolant_temperature=290,
                                              adiabatic_rise=200, cooling=2, conversion="0.9",
                                              max_temperature=360)
    tank = sludge_age_certificate(volume=3000, solids=3, waste_flow=40, waste_solids=10,
                                  flow=10000, pollution="0.25", min_age=15, max_ratio="0.3")
    pack = battery_pack_certificate(series=14, parallel=4, cell_voltage="3.6", cell_capacity=3,
                                    current=10, min_energy=600, min_hours="1.2")
    outfall = stream_mix_certificate(flow1=100, concentration1=5, flow2=400, concentration2="0.5",
                                     max_concentration="1.5")
    good = {"reactor": reactor, "tank": tank, "pack": pack, "outfall": outfall}
    bad = {}
    c = copy.deepcopy(reactor)
    c["cooling"] = {"num": 1, "den": 1}
    bad["reactor_weak_cooling"] = c
    c = copy.deepcopy(tank)
    c["wasteFlow"] = {"num": 80, "den": 1}
    bad["tank_overwasted"] = c
    c = copy.deepcopy(pack)
    c["current"] = {"num": 12, "den": 1}
    bad["pack_heavy_load"] = c
    c = copy.deepcopy(outfall)
    c["concentration1"] = {"num": 6, "den": 1}
    bad["outfall_rich"] = c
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
                (out / f"{prefix}_reactor_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
