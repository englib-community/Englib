#!/usr/bin/env python3
"""Certify four nanotechnology claims. All data are invented, or rounded from textbook values.

1. **Powder**: Cu Kα (0.15406 nm), a peak 0.01 rad wide at cos θ = 0.95, K = 0.9: crystallites at
   most 15 nm.
2. **Quantum well**: 2 nm wide, h²/(8m) = 0.376 eV·nm² (free electron mass): at least 0.28 eV
   between the first two levels.
3. **Nanoparticles**: radius 10 nm, density 3900 kg/m³: at least 75 000 m²/kg (75 m²/g).
4. **Tip**: I₀ = 1000 nA, κ = 10 per nm, a 0.5 nm gap: at most 0.05 nA.

Cases:
* ``powder``, ``well``, ``particles``, ``tip``: certified;
* ``powder_sharp`` (tampered): a 0.008 rad peak: refused;
* ``well_wide`` (tampered): 3 nm: refused;
* ``particles_coarse`` (tampered): 20 nm radius: refused, with the radius needed;
* ``tip_close`` (tampered): a 0.45 nm gap: refused.

Usage:
    python3 nanoscale_checks.py            # build, check, print a summary
    python3 nanoscale_checks.py --write    # also refresh examples/certificates/

Question: How big are my crystals, how wide is my gap, how much surface do my particles have, how
    much current leaks?
Topic: Materials, light and thin films
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, box_gap_certificate, crystal_size_certificate,
                         specific_surface_certificate, tunnel_current_certificate)


def main() -> int:
    powder = crystal_size_certificate(shape_factor="0.9", wavelength="0.15406", width="0.01",
                                      cos_theta="0.95", max_size=15)
    well = box_gap_certificate(constant="0.376", size=2, level=1, min_gap="0.28")
    particles = specific_surface_certificate(density=3900, radius="0.00000001", min_surface=75000)
    tip = tunnel_current_certificate(prefactor=1000, decay=10, gap="0.5", max_current="0.05")
    good = {"powder": powder, "well": well, "particles": particles, "tip": tip}
    bad = {}
    c = copy.deepcopy(powder)
    c["width"] = {"num": 8, "den": 1000}
    bad["powder_sharp"] = c
    c = copy.deepcopy(well)
    c["size"] = {"num": 3, "den": 1}
    bad["well_wide"] = c
    c = copy.deepcopy(particles)
    c["radius"] = {"num": 2, "den": 100000000}
    bad["particles_coarse"] = c
    c = copy.deepcopy(tip)
    c["gap"] = {"num": 45, "den": 100}
    bad["tip_close"] = c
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
                (out / f"{prefix}_nanoscale_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
