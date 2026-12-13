#!/usr/bin/env python3
"""How large can the base shear and the torsion of a building get, from its modes?

A building's first two modes have close frequencies (2.0 and 2.1 Hz, a sway and a twist), the
third is far (6.5 Hz). A response spectrum gives the peak of each quantity in each mode, but the
peaks do not occur together: they are combined by the CQC rule (each pair of modes weighted by
its correlation, Der Kiureghian 1981, 5 % damping). The certificate claims an interval for each
combined value; the Lean checker brackets every correlation exactly and proves that the value
lies in it.

With close modes, SRSS (which ignores correlation) is wrong in both directions: it
underestimates the base shear (peaks of the same sign) and overestimates the torsion (opposite
signs). Refused: the SRSS base shear claimed as the CQC value, a CQC certificate without its
damping ratio, and an SRSS lower bound that is too high.

The numbers are invented for the example; no code is applied.

Usage:
    python3 modal_combination.py            # build, check, print a summary
    python3 modal_combination.py --write    # also refresh examples/certificates/

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import json
import sys
from copy import deepcopy

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, cqc, modal_combination_certificate, srss

FREQUENCIES = [2, "2.1", "6.5"]       # Hz
DAMPING = "0.05"
PEAKS = {"base shear (kN)": [1000, 800, 200], "torsion (kNm)": [500, -450, 30]}


def main() -> int:
    from fractions import Fraction as F
    freqs = [F(f) for f in FREQUENCIES]
    good = modal_combination_certificate(PEAKS, "cqc", freqs, F(DAMPING))
    srss_cert = modal_combination_certificate(PEAKS, "srss")
    shear_srss = srss_cert["responses"][0]
    as_cqc = deepcopy(good)
    as_cqc["responses"][0]["upper"] = shear_srss["upper"]
    as_cqc["responses"][0]["lower"] = shear_srss["lower"]
    no_damping = deepcopy(good)
    del no_damping["damping"]
    high_lower = deepcopy(srss_cert)
    high_lower["responses"][1]["lower"] = {"num": 700, "den": 1}
    bad = {"modal_srss_as_cqc": as_cqc, "modal_no_damping": no_damping,
           "modal_lower": high_lower}
    results = check([good, srss_cert] + list(bad.values()))
    fl = [float(f) for f in freqs]
    for name, p in PEAKS.items():
        print(f"{name:16s} SRSS {srss(p):8.1f}   CQC {cqc(p, fl, float(DAMPING)):8.1f}")
    names = ["modal_cqc_building", "modal_srss_building"] + \
        [f"(should fail) {k}" for k in bad]
    ok_all = True
    print()
    for name, res in zip(names, results):
        print(f"{name:34s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in [("valid_modal_cqc_building", good),
                        ("valid_modal_srss_building", srss_cert)] + \
                [(f"invalid_{k}", c) for k, c in bad.items()]:
            (out / f"{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
