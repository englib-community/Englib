#!/usr/bin/env python3
"""Certify three claims of a small process. All data are invented.

1. **Burner**: methane burnt with 20% excess air (3.76 moles of N₂ per mole of O₂), fuel and
   air at 298.15 K: the flame (no heat lost, no dissociation) is between 2000 K and 2200 K, with
   the NASA Glenn data. The heat of the reaction comes from the enthalpies of formation in that
   data; nothing else is typed in.
2. **Reactor**: a first order reaction with rate constant 0.01 per second and 300 s of residence
   time converts at least 85% in three equal stirred tanks in a row, and at least 95% in a tube
   of the same volume.
3. **Catalyst bed**: air (1.8e-5 Pa·s, 1.2 kg/m³) through 2 m of 3 mm particles (void fraction
   0.4) at 0.5 m/s loses at most 5 kPa (Ergun).

Cases:
* ``burner``, ``three_tanks``, ``tube``, ``catalyst_bed``: certified;
* ``burner_too_hot`` (tampered): 2200 K to 2400 K claimed: refused (the flame is colder);
* ``one_tank`` (tampered): one tank for 85%: refused (it converts 75%);
* ``bed_fine_particles`` (tampered): 2 mm particles: refused, with the pressure drop.

Usage:
    python3 chemical_process.py            # build, check, print a summary
    python3 chemical_process.py --write    # also refresh examples/certificates/

Question: How hot is my flame, how much does my reactor convert, what does my bed cost in
    pressure?
Topic: Chemical and food processes
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, flame_temperature_certificate,
                         packed_bed_certificate, reactor_conversion_certificate)


def main() -> int:
    burner = flame_temperature_certificate(fuel="CH4", air_ratio="1.2",
                                           nitrogen_per_oxygen="3.76",
                                           inlet_temperature="298.15", low=2000, high=2200)
    tanks = reactor_conversion_certificate(reactor="tanks", tanks=3, rate_constant="0.01",
                                           residence_time=300, min_conversion="0.85")
    tube = reactor_conversion_certificate(reactor="plug", rate_constant="0.01",
                                          residence_time=300, min_conversion="0.95")
    bed = packed_bed_certificate(viscosity="0.000018", density="1.2", void_fraction="0.4",
                                 particle_diameter="0.003", speed="0.5", length=2,
                                 max_pressure_drop=5000)
    good = {"burner": burner, "three_tanks": tanks, "tube": tube, "catalyst_bed": bed}
    bad = {}
    c = copy.deepcopy(burner)
    c["low"], c["high"] = {"num": 2200, "den": 1}, {"num": 2400, "den": 1}
    bad["burner_too_hot"] = c
    c = copy.deepcopy(tanks)
    c["tanks"] = 1
    bad["one_tank"] = c
    c = copy.deepcopy(bed)
    c["particleDiameter"] = {"num": 2, "den": 1000}
    bad["bed_fine_particles"] = c
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(refused) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(refused)")
        print(f"{name:30s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_process_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
