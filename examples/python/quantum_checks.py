#!/usr/bin/env python3
"""Certify four nanotechnology claims. All data are invented, for illustration only.

1. **Quantum well**: 5 nm wide, effective mass 0.067 times the electron's, level 1: at most
   4 × 10⁻²⁰ J (Planck's constant given as data).
2. **Single-electron island**: 1 aF: charging energy at least 10 times the thermal energy at
   77 K (charge and Boltzmann's constant given as data).
3. **Nanobubble**: radius 100 nm in water (0.072 N/m): at most 1.5 MPa above the outside.
4. **Sputtered film**: 0.1 nm/s for 1000 s: between 95 and 105 nm.

Cases:
* ``well``, ``island``, ``bubble``, ``film``: certified;
* ``well_narrow`` (tampered): 4.5 nm: refused;
* ``island_large`` (tampered): 2 aF: refused;
* ``bubble_small`` (tampered): 90 nm: refused;
* ``film_short`` (tampered): 900 s: refused.

Usage:
    python3 quantum_checks.py            # build, check, print a summary
    python3 quantum_checks.py --write    # also refresh examples/certificates/

Question: How high is the confined level, does my island block single electrons, what pressure
    is in a nanobubble, how thick is my film?
Topic: Materials, light and thin films
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, confinement_energy_certificate,
                         coulomb_blockade_certificate, film_thickness_certificate,
                         laplace_pressure_certificate)


def main() -> int:
    well = confinement_energy_certificate(planck="6.62607015e-34", mass="6.1037e-32",
                                          width="5e-9", level=1, max_energy="4e-20")
    island = coulomb_blockade_certificate(charge="1.602176634e-19", capacitance="1e-18",
                                          boltzmann="1.380649e-23", temperature=77, ratio=10)
    bubble = laplace_pressure_certificate(tension="0.072", radius="1e-7", max_pressure=1500000)
    film = film_thickness_certificate(rate="0.1", time=1000, low=95, high=105)
    good = {"well": well, "island": island, "bubble": bubble, "film": film}
    bad = {}
    c = copy.deepcopy(well)
    c["width"] = {"num": 45, "den": 10000000000}
    bad["well_narrow"] = c
    c = copy.deepcopy(island)
    c["capacitance"] = {"num": 2, "den": 1000000000000000000}
    bad["island_large"] = c
    c = copy.deepcopy(bubble)
    c["radius"] = {"num": 9, "den": 100000000}
    bad["bubble_small"] = c
    c = copy.deepcopy(film)
    c["time"] = {"num": 900, "den": 1}
    bad["film_short"] = c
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
                (out / f"{prefix}_quantum_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
