#!/usr/bin/env python3
"""Where is each natural frequency of a three-storey frame? The checker proves, with exact
fractions, that frequency number 1, 2 and 3 each lie within 1 % of the values a program found,
for every mode of the model. All data are invented.

Usage:
    python3 mode_frequencies_frame.py            # build, check, print a summary
    python3 mode_frequencies_frame.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, mode_brackets, mode_frequencies_certificate

# Shear frame: floor masses (kg) and storey stiffnesses (N/m), ground floor first.
k1, k2, k3 = 60_000_000, 50_000_000, 40_000_000
K = [[k1 + k2, -k2, 0], [-k2, k2 + k3, -k3], [0, -k3, k3]]
M = [[20000, 0, 0], [0, 20000, 0], [0, 0, 15000]]

MODES = mode_brackets(K, M, 3, rel=0.01)
GOOD = {"mode_frequencies_frame": mode_frequencies_certificate(K=K, M=M, modes=MODES)}
# A wrong claim: the second frequency (about 10.1 Hz) said to be between 10.5 and 11 Hz.
BAD = {"mode_frequencies_frame_wrong": mode_frequencies_certificate(
    K=K, M=M, modes=[(2, F(105, 10), 11)])}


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
