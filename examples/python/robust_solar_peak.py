#!/usr/bin/env python3
"""Does a solar panel never give more power than its inverter takes, at any voltage, light and
temperature in their ranges? All data are invented.

Usage:
    python3 robust_solar_peak.py            # build, check, print a summary
    python3 robust_solar_peak.py --write    # also refresh examples/certificates/

Topic: Electrical power and wiring
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, robust_certificate

V, IL, I0, VT = inp(0), inp(1), inp(2), inp(3)
# One-diode model of a panel of 60 cells: current IL − I0 (exp(V / VT) − 1), power V times it.
# The power is highest at a voltage inside the range (the maximum power point).
POWER = V * (IL - I0 * (exp(V / VT) - 1))
INPUTS = [("voltage V", 20, 33),
          ("light current A", F(85, 10), F(95, 10)),
          ("dark current A", F(1, 10**8), F(2, 10**8)),
          ("thermal voltage of the panel V", F(18, 10), F(19, 10))]

# The highest power is about 302 W: an inverter limit of 302.5 W holds, 300 W does not.
GOOD = {"robust_solar_peak": robust_certificate(formula=POWER, inputs=INPUTS, high=F(3025, 10))}
BAD = {"robust_solar_peak_small": robust_certificate(formula=POWER, inputs=INPUTS, high=300)}


def main() -> int:
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:34s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
