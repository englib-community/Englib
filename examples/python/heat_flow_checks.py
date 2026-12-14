#!/usr/bin/env python3
"""Certify four fluid and heat claims. All data are invented, except the constants, which carry
their source in the certificate's data.

1. **Hot tank**: 2 m² at 373 K with emissivity 0.9, in a room at 293 K: at most 1250 W lost by
   radiation.
2. **Car**: C_d 0.3, 2.2 m² of frontal area, 30 m/s in air of 1.2 kg/m³: at most 11 kW against
   drag.
3. **Grit channel**: sand grains of 0.1 mm (1650 kg/m³ denser than water) in a tank 3 m deep and
   30 m long with water at 1 cm/s: caught.
4. **Desalination**: seawater (600 mol/m³, two ions) at 298 K, 60 bar applied, permeability
   3 × 10⁻¹² m/(s·Pa): at least 9 µm/s of water (R = 8.314462618 J/(mol·K), the SI value).

Cases:
* ``tank``, ``car``, ``grit``, ``desalination``: certified;
* ``tank_hotter`` (tampered): 400 K: refused;
* ``car_faster`` (tampered): 40 m/s: refused;
* ``grit_fine`` (tampered): 0.02 mm grains: refused;
* ``desalination_low_pressure`` (tampered): 40 bar: refused, with the pressure needed.

Usage:
    python3 heat_flow_checks.py            # build, check, print a summary
    python3 heat_flow_checks.py --write    # also refresh examples/certificates/

Question: How much heat does my tank radiate, how much power does drag take, does my tank catch
    the sand, how much water does my membrane give?
Topic: Pipes, pumps, tanks and water
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, drag_power_certificate, radiation_loss_certificate,
                         reverse_osmosis_certificate, settling_capture_certificate)


def main() -> int:
    tank = radiation_loss_certificate(emissivity="0.9", area=2, surface=373, surroundings=293,
                                      max_loss=1250)
    car = drag_power_certificate(density="1.2", drag_coefficient="0.3", area="2.2", speed=30,
                                 max_power=11000)
    grit = settling_capture_certificate(extra_density=1650, gravity="9.81", viscosity="0.001",
                                        diameter="0.0001", depth=3, length=30, flow_speed="0.01")
    desalination = reverse_osmosis_certificate(permeability="0.000000000003", pressure=6000000,
                                               vant_hoff=2, concentration=600,
                                               gas_constant="8.314462618", temperature=298,
                                               min_flux="0.000009")
    good = {"tank": tank, "car": car, "grit": grit, "desalination": desalination}
    bad = {}
    c = copy.deepcopy(tank)
    c["surface"] = {"num": 400, "den": 1}
    bad["tank_hotter"] = c
    c = copy.deepcopy(car)
    c["speed"] = {"num": 40, "den": 1}
    bad["car_faster"] = c
    c = copy.deepcopy(grit)
    c["diameter"] = {"num": 2, "den": 100000}
    bad["grit_fine"] = c
    c = copy.deepcopy(desalination)
    c["pressure"] = {"num": 4000000, "den": 1}
    bad["desalination_low_pressure"] = c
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
                (out / f"{prefix}_heat_flow_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
