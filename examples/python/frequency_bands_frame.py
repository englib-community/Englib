#!/usr/bin/env python3
"""A fan on the roof of a three-storey frame: do the frame's natural frequencies stay away from
the fan's speed, with a 10 % margin? The checker proves it for every mode of the model, with
exact fractions, without computing the frequencies. All data are invented.

Usage:
    python3 frequency_bands_frame.py            # build, check, print a summary
    python3 frequency_bands_frame.py --write    # also refresh examples/certificates/

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, frequency_bands_certificate

# Shear frame: floor masses (kg) and storey stiffnesses (N/m), ground floor first.
MASS = [20000, 20000, 15000]
STIFF = [60_000_000, 50_000_000, 40_000_000]
k1, k2, k3 = STIFF
K = [[k1 + k2, -k2, 0], [-k2, k2 + k3, -k3], [0, -k3, k3]]
M = [[MASS[0], 0, 0], [0, MASS[1], 0], [0, 0, MASS[2]]]
MARGIN = F(10, 100)  # keep frequencies 10 % away from the fan's speed range


def band(rpm_low, rpm_high):
    """The fan's speed range in hertz, widened by the margin on both sides."""
    return (F(rpm_low, 60) * (1 - MARGIN), F(rpm_high, 60) * (1 + MARGIN))


GOOD = {"frequency_bands_frame": frequency_bands_certificate(
    K=K, M=M, above=F(35, 10), bands=[band(480, 540)])}
# A faster fan setting, 570 to 630 rpm: the second mode (about 10.1 Hz) is in its band.
BAD = {"frequency_bands_frame_fast_fan": frequency_bands_certificate(
    K=K, M=M, above=F(35, 10), bands=[band(570, 630)])}


def main() -> int:
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
