#!/usr/bin/env python3
"""Certify three biomedical calculations. All data are invented; models only, not medical
advice.

1. **Infusion pump**: 10 mL/h of a 1 mg/mL solution for 24 h, body weight 70 kg: the dose is
   between 3 and 4 mg/kg (a range standing for a prescription).
2. **Indicator dilution**: 5 mg of dye, a sample every second downstream (recirculation
   removed): the flow (cardiac output) is between 0.10 and 0.13 L/s.
3. **Ultrasound**: at a border between materials of impedance 1.70 and 1.38 MRayl (values of
   the order of muscle and fat), at most 2% of the energy is sent back.

Cases:
* ``infusion``, ``dilution``, ``echo``: certified;
* ``infusion_double_rate`` (tampered): 20 mL/h: refused, with the rate for the middle of the
  range;
* ``dilution_high_claim`` (tampered): at least 0.12 L/s claimed: refused;
* ``echo_bone`` (tampered): 1.63 against 7.8 MRayl (of the order of bone): refused.

Usage:
    python3 biomedical_checks.py            # build, check, print a summary
    python3 biomedical_checks.py --write    # also refresh examples/certificates/

Question: Does my pump give the dose, is my dilution flow right, how much ultrasound comes back?
Topic: Biotechnology and health
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, dye_dilution_certificate,
                         infusion_dose_certificate, ultrasound_echo_certificate)

SAMPLES = ["0", "1", "4", "7", "8", "7", "5.5", "4", "3", "2", "1.2", "0.6", "0.2"]


def main() -> int:
    infusion = infusion_dose_certificate(rate=10, concentration=1, weight=70, hours=24,
                                         min_dose=3, max_dose=4)
    dilution = dye_dilution_certificate(dose=5, step=1, samples=SAMPLES, min_flow="0.10",
                                        max_flow="0.13")
    echo = ultrasound_echo_certificate(impedance1="1.70", impedance2="1.38", max_echo="0.02")
    good = {"infusion": infusion, "dilution": dilution, "echo": echo}
    bad = {}
    c = copy.deepcopy(infusion)
    c["rate"] = {"num": 20, "den": 1}
    bad["infusion_double_rate"] = c
    c = copy.deepcopy(dilution)
    c["minFlow"] = {"num": 12, "den": 100}
    bad["dilution_high_claim"] = c
    bad["echo_bone"] = ultrasound_echo_certificate(impedance1="1.63", impedance2="7.8",
                                                   max_echo="0.02")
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
                (out / f"{prefix}_biomedical_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
