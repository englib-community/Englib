#!/usr/bin/env python3
"""Certify three claims about small devices. All data are invented.

1. **Chip yield**: 0.1 defects per cm² and dies of 1 cm²: at least 90% of the dies are free of
   defects (Poisson model).
2. **AFM cantilever**: silicon (169 GPa, 2330 kg/m³), 200 µm long, 30 µm wide, 2 µm thick, with
   24% of its mass moving with the tip: it vibrates at least at 65 kHz.
3. **Mass sensor**: a resonator of stiffness 20 N/m drops from 100000 Hz to 99990 Hz: the mass
   added is between 1.0e-14 and 1.03e-14 kg (10 picograms).

Cases:
* ``chip``, ``cantilever``, ``mass_sensor``: certified;
* ``chip_2cm2`` (tampered): dies of 2 cm²: refused;
* ``cantilever_long`` (tampered): 250 µm long: refused;
* ``mass_sensor_wrong`` (tampered): 2e-14 kg claimed: refused, with the mass read.

Usage:
    python3 nano_checks.py            # build, check, print a summary
    python3 nano_checks.py --write    # also refresh examples/certificates/

Question: How many of my chips are good, how fast does my cantilever vibrate, how much mass
    did my sensor catch?
Topic: Materials, light and thin films
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, cantilever_frequency_certificate, check,
                         chip_yield_certificate, mass_sensor_certificate)


def main() -> int:
    chip = chip_yield_certificate(density="0.1", area=1, min_yield="0.9")
    beam = cantilever_frequency_certificate(modulus=169e9, density=2330, mass_share="0.24",
                                            width="30e-6", thickness="2e-6", length="200e-6",
                                            min_frequency=65000)
    sensor = mass_sensor_certificate(stiffness=20, before=100000, after=99990,
                                     min_mass="1.0e-14", max_mass="1.03e-14")
    good = {"chip": chip, "cantilever": beam, "mass_sensor": sensor}
    bad = {}
    c = copy.deepcopy(chip)
    c["area"] = {"num": 2, "den": 1}
    bad["chip_2cm2"] = c
    c = copy.deepcopy(beam)
    c["length"] = {"num": 1, "den": 4000}
    bad["cantilever_long"] = c
    c = copy.deepcopy(sensor)
    c["minMass"] = {"num": 2, "den": 10 ** 14}
    c["maxMass"] = {"num": 3, "den": 10 ** 14}
    bad["mass_sensor_wrong"] = c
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
                (out / f"{prefix}_nano_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
