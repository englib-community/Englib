#!/usr/bin/env python3
"""Does any ply of a laminate fail, for every combination of loads in their ranges?

**A cross ply, by hand.** Four plies of 1/4 mm at 0, 90, 90 and 0 degrees, stiffness 140 000 MPa
along the fibres and 10 000 MPa across them, without lateral contraction (Poisson's ratio 0, to
keep the sums short). A force of 300 N per mm of width along x stretches all plies alike: the
mean stiffness is 75 000 MPa over 1 mm, so the strain is 300 / 75 000 = 0.004. The plies at 0
degrees carry 140 000 · 0.004 = 560 MPa along their fibres, of 1500 allowed; the plies at 90
degrees carry 10 000 · 0.004 = 40 MPa across theirs, of 50 allowed. So the first ply to fail would
be one at 90 degrees, and the greatest stress over strength is 40/50 = 0.8. Accepted.

**A quasi-isotropic skin**, eight plies at 0, 45, -45, 90 degrees and back, under a pull, a shear in
either direction and a small bending moment, each within a range, by the Tsai-Wu criterion:

* accepted: the shear from -90 to 90 N/mm;
* refused: from -180 to 180 N/mm, with the ply and the loads that fail first;
* refused: a direction that is not exactly on the unit circle.

All data are invented (values of the size usual for carbon fibres in epoxy).

Usage:
    python3 laminate.py            # build, check, print a summary
    python3 laminate.py --write    # also refresh examples/certificates/

Question: Does any ply of my composite laminate fail under these loads?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, laminate_certificate, laminate_peak

STRENGTHS = {"xt": 1500, "xc": 1200, "yt": 50, "yc": 250, "s": 70}         # MPa
SIMPLE = {"simple": {"e1": 140_000, "e2": 10_000, "g12": 5_000, "nu12": 0, **STRENGTHS}}
CARBON = {"carbon": {"e1": 140_000, "e2": 10_000, "g12": 5_000, "nu12": F(3, 10), "f12": 0,
                     **STRENGTHS}}
CROSS = [("simple", a, F(1, 4)) for a in (0, 90, 90, 0)]
SKIN = [("carbon", a, F(1, 8)) for a in (0, 45, -45, 90, 90, -45, 45, 0)]


def skin(shear):
    return dict(forces=((0, 120), 0, (-shear, shear)), moments=((-5, 5), 0, 0))


GOOD = {"cross_ply": laminate_certificate("max-stress", SIMPLE, CROSS, forces=(300, 0, 0),
                                          name="cross ply"),
        "skin": laminate_certificate("tsai-wu", CARBON, SKIN, name="skin", **skin(90))}
TILTED = copy.deepcopy(GOOD["cross_ply"])
TILTED["plies"][0]["direction"] = ["7/10", "7/10"]
BAD = {"skin_180": laminate_certificate("tsai-wu", CARBON, SKIN, **skin(180)),
       "cross_ply_400": laminate_certificate("max-stress", SIMPLE, CROSS, forces=(400, 0, 0)),
       "cross_ply_direction": TILTED}


def main() -> int:
    for shear in (90, 180):
        v, ply = laminate_peak("tsai-wu", CARBON, SKIN, **skin(shear))
        print(f"skin, shear up to {shear} N/mm: Tsai-Wu {v:.4f} in ply {ply} (floating point)")
    results = check(list(GOOD.values()) + list(BAD.values()))
    ok_all = True
    for name, res in zip(list(GOOD) + [f"(refused) {k}" for k in BAD], results):
        print(f"{name:32s} {res.raw['summary'][:170] if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(refused)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_laminate_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
