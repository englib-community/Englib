#!/usr/bin/env python3
"""Does a pump beat the pipes for every flow and speed in their ranges? Its head comes from the
maker's chart, read on smooth curves along both inputs. All data are invented.

Usage:
    python3 robust_pump_chart.py            # build, check, print a summary
    python3 robust_pump_chart.py --write    # also refresh examples/certificates/

Topic: Pipes, pumps, tanks and water
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, curve2, inp, robust_certificate

FLOW, SPEED = inp(0), inp(1)
# Pump head (m) on a grid: one row per speed (rpm), one value per flow (m³/h). Invented values;
# a real check reads them from the maker's chart.
FLOWS = [0, 10, 20, 30, 40]
SPEEDS = [1200, 1450, 1750]
HEAD = [
    [F(219, 10), F(211, 10), F(187, 10), F(147, 10), F(91, 10)],
    [32, F(312, 10), F(288, 10), F(248, 10), F(192, 10)],
    [F(466, 10), F(458, 10), F(434, 10), F(394, 10), F(338, 10)],
]
STATIC, LOSS = 12, F(5, 1000)  # m, and m per (m³/h)²: the pipes need 12 + 0.005 Q²
# Head left over after the pipes (m): the pump delivers the flow if this stays above 0.
MARGIN = curve2(FLOW, SPEED, FLOWS, SPEEDS, HEAD) - (STATIC + LOSS * FLOW * FLOW)

GOOD = {"robust_pump_chart": robust_certificate(
    formula=MARGIN, inputs=[("flow m3/h", 10, 30), ("speed rpm", 1350, 1550)], low=0)}
# Up to 40 m³/h at speeds down to 1200 rpm, the pump falls short: refused.
BAD = {"robust_pump_chart_slow": robust_certificate(
    formula=MARGIN, inputs=[("flow m3/h", 10, 40), ("speed rpm", 1200, 1550)], low=0)}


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
