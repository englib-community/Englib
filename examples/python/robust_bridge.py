#!/usr/bin/env python3
"""Does a strain-gauge amplifier stay within its output range when every part varies? A bridge of
four resistors (one is the gauge), a supply and an amplifier: seven inputs, and each resistor
appears twice in the formula. All data are invented.

Usage:
    python3 robust_bridge.py            # build, check, print a summary
    python3 robust_bridge.py --write    # also refresh examples/certificates/

Topic: Electronics
"""

from __future__ import annotations

import itertools
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

V, R1, R2, R3, RG, G, OFF = (inp(i) for i in range(7))
# Output (V): gain times the bridge voltage, plus the amplifier's offset.
OUT = G * V * (R2 / (R1 + R2) - R3 / (R3 + RG)) + OFF
INPUTS = [("supply V", F(49, 10), F(51, 10)),
          # Three fixed resistors, 350 ohm within 0.1 %.
          ("R1 ohm", F(34965, 100), F(35035, 100)),
          ("R2 ohm", F(34965, 100), F(35035, 100)),
          ("R3 ohm", F(34965, 100), F(35035, 100)),
          # The gauge: 350 ohm, up to 0.4 % more under the largest strain.
          ("gauge ohm", F(350), F(3514, 10)),
          ("gain", F(190), F(210)),
          ("offset V", F(-5, 1000), F(5, 1000))]


def corners():
    """The output at every corner of the input ranges (a solver's estimate: not a proof)."""
    def out(v, r1, r2, r3, rg, g, off):
        return g * v * (r2 / (r1 + r2) - r3 / (r3 + rg)) + off
    vals = [out(*c) for c in itertools.product(*[(lo, hi) for _, lo, hi in INPUTS])]
    return min(vals), max(vals)


LOW, HIGH = corners()
# The output must stay within -0.9 V and 1.9 V (the next stage's input range).
GOOD = {"robust_bridge": robust_certificate(formula=OUT, inputs=INPUTS, low=F(-9, 10),
                                            high=F(19, 10), split=20)}
# A top limit 1 mV below the highest output: refused.
BAD = {"robust_bridge_tight": robust_certificate(formula=OUT, inputs=INPUTS, low=F(-9, 10),
                                                 high=HIGH - F(1, 1000), split=20)}


def main() -> int:
    print(f"corners: output from {float(LOW):.4f} V to {float(HIGH):.4f} V")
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
