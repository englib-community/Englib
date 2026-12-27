#!/usr/bin/env python3
"""Do formulas with min, max and square roots stay within their limits? All data are invented.

A buckling curve for heights of 1 to 10 m, whose square root looks undefined until the heights are
cut into parts; a command that is cut to the range of its valve; a section that gets weaker when its
plates are thin. The same formulas, as plain Python functions: `formulas_with_limits.py`.

Usage:
    python3 robust_corners.py            # check, print a summary
    python3 robust_corners.py --write    # also refresh examples/certificates/

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, clip, curve, inp, maximum, minimum,
                         robust_certificate, sqrt)


def reserve(height, load):
    """Resistance over load of a column with a small bow (Ayrton and Perry, 1886)."""
    slender = F(21, 100) * height
    bow = F(3, 10) * maximum(slender - F(1, 5), 0)
    half = (1 + bow + slender ** 2) / 2
    return minimum(1, 1 / (half + sqrt(half ** 2 - slender ** 2))) * 1835 / load


COLUMN = [("height in m", 1, 10), ("load in kN", 200, 250)]
COMMAND = [("error", -5, 5), ("speed", -10, 10)]
SECTION = [("width in mm", 80, 100), ("thickness in mm", 6, 10), ("stress in kN/cm2", 18, 22)]
THIN = clip((inp(0) / inp(1) - 10) / 4, 0, 1)
X = [("x", -1, 2)]

GOOD = {
    "robust_buckling_curve": robust_certificate(
        formula=reserve(inp(0), inp(1)), inputs=COLUMN, low=F(7, 5)),
    "robust_limited_command": robust_certificate(
        formula=clip(3 * inp(0) - inp(1) / 2, -2, 2), inputs=COMMAND, low=-2, high=2),
    "robust_section_class": robust_certificate(
        formula=8000 / ((F(6425, 10) - F(729, 10) * THIN) * inp(2)), inputs=SECTION, high=1),
    "robust_absolute_value": robust_certificate(
        formula=abs(inp(0)) - maximum(inp(0), -inp(0)), inputs=X, low=F(-1, 100), high=F(1, 100)),
}
BAD = {
    "robust_buckling_curve_heavy": robust_certificate(
        formula=reserve(inp(0), inp(1)), inputs=COLUMN, low=2),
    # no value at x = 0 and below: the divisor is 0
    "robust_corner_divisor": robust_certificate(
        formula=1 / maximum(inp(0), 0), inputs=X, high=1000000),
    # the table ends at 1; the formula only rises, so its lowest value is inside the table
    "robust_curve_outside": robust_certificate(
        formula=curve(inp(0), [(-1, 0), (0, 1), (1, 2)]), inputs=X, low=-1),
    # three values for an operation of two
    "robust_min_of_three": {
        **robust_certificate(formula=minimum(inp(0), 1), inputs=X, high=1),
        "formula": {"op": "min", "args": [{"input": 0}, {"const": "1"}, {"const": "2"}]}},
}


def main() -> int:
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:42s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
