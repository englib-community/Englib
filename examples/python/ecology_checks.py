#!/usr/bin/env python3
"""Certify four environmental biotechnology claims. All data are invented, except the constants,
which carry their source in the certificate's data.

1. **Soil screening**: 300 samples, each with a 1% chance of an active strain: at least a 95%
   chance of a hit.
2. **Chemostat**: μ_max 0.6 per hour, K_s 0.1 g/L, yield 0.5, dilution 0.3 per hour, 10 g/L of
   feed: at least 4.9 g/L of biomass.
3. **Greenhouse**: an enemy with attack rate 0.02, conversion 0.1 and death rate 0.1: the pest
   held at 60 per plant at most.
4. **Nanoparticles**: 50 nm radius in water at 298 K (viscosity 0.89 mPa·s): at least
   4.8 × 10⁻¹² m²/s (k_B = 1.380649 × 10⁻²³ J/K, the SI value).

Cases:
* ``soil``, ``chemostat``, ``greenhouse``, ``particles``: certified;
* ``soil_rare`` (tampered): a 0.5% chance: refused;
* ``chemostat_washout`` (tampered): dilution 0.6 per hour: refused;
* ``greenhouse_short_lived`` (tampered): death rate 0.15: refused;
* ``particles_large`` (tampered): 100 nm: refused.

Usage:
    python3 ecology_checks.py            # build, check, print a summary
    python3 ecology_checks.py --write    # also refresh examples/certificates/

Question: Will my screening find something, does my chemostat wash out, does my enemy hold the
    pest, how fast do my particles move?
Topic: Biotechnology and health
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, chemostat_biomass_certificate,
                         particle_diffusion_certificate, pest_balance_certificate,
                         screening_hits_certificate)


def main() -> int:
    soil = screening_hits_certificate(probability="0.01", samples=300, min_chance="0.95")
    chemostat = chemostat_biomass_certificate(mu_max="0.6", half_saturation="0.1", yield_="0.5",
                                              dilution="0.3", feed=10, min_biomass="4.9")
    greenhouse = pest_balance_certificate(growth="0.5", attack="0.02", conversion="0.1",
                                          death="0.1", max_pest=60)
    particles = particle_diffusion_certificate(boltzmann="0.00000000000000000000001380649",
                                               temperature=298, viscosity="0.00089",
                                               radius="0.00000005",
                                               min_diffusivity="0.0000000000048")
    good = {"soil": soil, "chemostat": chemostat, "greenhouse": greenhouse, "particles": particles}
    bad = {}
    c = copy.deepcopy(soil)
    c["probability"] = {"num": 5, "den": 1000}
    bad["soil_rare"] = c
    c = copy.deepcopy(chemostat)
    c["dilution"] = {"num": 6, "den": 10}
    bad["chemostat_washout"] = c
    c = copy.deepcopy(greenhouse)
    c["death"] = {"num": 15, "den": 100}
    bad["greenhouse_short_lived"] = c
    c = copy.deepcopy(particles)
    c["radius"] = {"num": 1, "den": 10000000}
    bad["particles_large"] = c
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
                (out / f"{prefix}_ecology_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
