#!/usr/bin/env python3
"""Certify three fluid and heat claims. All data are invented.

1. **Chimney**: 1.2 m across, lowest natural frequency 2.5 Hz, Strouhal number 0.2: wind up
   to 10 m/s, with a margin of 1.25 on the frequency, cannot make it resonate by shedding
   vortices (the critical speed is 15 m/s).
2. **Steam pipe**: 50 mm outer radius, insulated to 100 mm (0.04 W/(m·K)), 10 W/(m²·K) to the
   air, 150 K above it: it loses at most 55 W per metre.
3. **Flowmeter**: a venturi with a 50 mm throat (beta 0.5, discharge coefficient 0.98) in
   water reads between 12.5 and 12.7 L/s at 20 kPa, the full scale of its transmitter.

Cases:
* ``chimney``, ``steam_pipe``, ``flowmeter``: certified;
* ``chimney_storm`` (tampered): wind up to 13 m/s: refused;
* ``thin_wire_insulation`` (tampered): a 2 mm wire under 1 mm of insulation, thinner than the
  critical radius: refused, with the warning that more insulation loses more heat there;
* ``flowmeter_short`` (tampered): 15 L/s needed: refused.

Usage:
    python3 fluid_heat_checks.py            # build, check, print a summary
    python3 fluid_heat_checks.py --write    # also refresh examples/certificates/

Question: Will the wind shake my chimney, how much heat does my pipe lose, does my flowmeter
    cover the flow?
Topic: Pipes, pumps, tanks and water
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, pipe_insulation_certificate,
                         venturi_flow_certificate, vortex_shedding_certificate)


def main() -> int:
    chimney = vortex_shedding_certificate(strouhal="0.2", diameter="1.2",
                                          natural_frequency="2.5", max_wind_speed=10,
                                          margin="1.25")
    pipe = pipe_insulation_certificate(conductivity="0.04", outside_coefficient=10,
                                       pipe_radius="0.05", outer_radius="0.1",
                                       temperature_difference=150, max_loss=55)
    meter = venturi_flow_certificate(discharge_coefficient="0.98", throat_area="0.0019635",
                                     beta="0.5", density=1000, pressure_difference=20000,
                                     min_flow="0.0125", max_flow="0.0127")
    good = {"chimney": chimney, "steam_pipe": pipe, "flowmeter": meter}
    bad = {}
    c = copy.deepcopy(chimney)
    c["maxWindSpeed"] = {"num": 13, "den": 1}
    bad["chimney_storm"] = c
    bad["thin_wire_insulation"] = pipe_insulation_certificate(
        conductivity="0.2", outside_coefficient=10, pipe_radius="0.002", outer_radius="0.003",
        temperature_difference=50, max_loss=5)
    c = copy.deepcopy(meter)
    c["minFlow"], c["maxFlow"] = {"num": 15, "den": 1000}, {"num": 2, "den": 100}
    bad["flowmeter_short"] = c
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
                (out / f"{prefix}_fluid_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
