#!/usr/bin/env python3
"""Certify four biomedical calculations. All data are invented; models only, not medical
advice.

1. **Stimulator**: rheobase 2 mA, chronaxie 0.3 ms: 0.2 ms pulses need at most 8 mA.
2. **Forearm**: 50 N held 0.35 m from the elbow, the muscle attached 0.04 m from it: at most
   450 N in the muscle.
3. **Fick**: 250 mL/min of oxygen used, 200 and 150 mL/L in arterial and venous blood: at least
   4.8 L/min of blood flow.
4. **Recording**: five beats between 60 and 100 per minute.

Cases:
* ``stimulator``, ``forearm``, ``fick``, ``recording``: certified;
* ``stimulator_short`` (tampered): 0.05 ms pulses: refused, with the width needed;
* ``forearm_heavy`` (tampered): 60 N: refused;
* ``fick_low_venous`` (tampered): 140 mL/L venous: refused;
* ``recording_narrow`` (tampered): at most 75 per minute: refused, naming the beat.

Usage:
    python3 body_checks.py            # build, check, print a summary
    python3 body_checks.py --write    # also refresh examples/certificates/

Question: Does my stimulator reach the nerve, how hard does the muscle pull, how much blood
    flows, is every beat in range?
Topic: Biotechnology and health
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, cardiac_output_certificate,
                         heart_rate_range_certificate, muscle_force_certificate,
                         stimulus_current_certificate)


def main() -> int:
    stimulator = stimulus_current_certificate(rheobase=2, chronaxie="0.3", width="0.2",
                                              max_current=8)
    forearm = muscle_force_certificate(weight=50, muscle_arm="0.04", load_arm="0.35",
                                       max_muscle=450)
    fick = cardiac_output_certificate(oxygen_use=250, arterial=200, venous=150,
                                      min_flow="4.8")
    recording = heart_rate_range_certificate(intervals=["0.8", "0.82", "0.79", "0.85", "0.78"],
                                             min_rate=60, max_rate=100)
    good = {"stimulator": stimulator, "forearm": forearm, "fick": fick, "recording": recording}
    bad = {}
    c = copy.deepcopy(stimulator)
    c["width"] = {"num": 5, "den": 100}
    bad["stimulator_short"] = c
    c = copy.deepcopy(forearm)
    c["weight"] = {"num": 60, "den": 1}
    bad["forearm_heavy"] = c
    c = copy.deepcopy(fick)
    c["venous"] = {"num": 140, "den": 1}
    bad["fick_low_venous"] = c
    c = copy.deepcopy(recording)
    c["maxRate"] = {"num": 75, "den": 1}
    bad["recording_narrow"] = c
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
                (out / f"{prefix}_body_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
