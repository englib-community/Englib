#!/usr/bin/env python3
"""The average neutron flux in fuel around a control-rod channel, with a guaranteed range.

A square block of fuel, 60 x 60 cm, with a fixed neutron source. In its middle there is a square
channel, 10 x 10 cm, holding a control rod. The rod is modelled as a perfect absorber: the flux
is 0 on the channel walls. The flux is also 0 on the outer edges. One-group diffusion:
−D Δφ + Σa φ = S in the fuel.

By symmetry only a quarter is modelled (0..30 cm by 0..30 cm). The symmetry lines x = 0 and
y = 0 are insulated (nothing flows across them). They meet the channel walls, which are held at
0: there an edge changes from insulated to held. The channel's corner points into the fuel, and
there the slope of the flux grows without limit, like r^(−1/3). The proof covers both.

Results:
* proved: the average flux in the fuel lies in the range printed below;
* refused: a claim that the average is within 1 % of its value without the rod. The rod lowers
  it by about 16 %.

All data are invented. A perfect absorber and one energy group are simplifications: this says
nothing about a real reactor's rod worth or its safety.

Usage:
    python3 plate_rod_channel.py            # build, check, print a summary
    python3 plate_rod_channel.py --write    # also refresh examples/certificates/

Question: What is the average neutron flux around a control-rod channel, within a guaranteed
    range?
Topic: Nuclear and radiation
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, plate_error_certificate, plate_fem, plate_goal

D = F(12, 10)                                   # diffusion coefficient, cm
SIGMA_A = F(3, 100)                             # absorption cross-section, 1/cm
SOURCE = [[1]]                                  # neutrons per cm³ per s
H = F(5, 2)                                     # cell size, cm
CELLS_PER_SIDE = 12                             # the quarter is 12 x 12 cells (30 x 30 cm)
CHANNEL = 2                                     # the quarter channel is 2 x 2 cells (5 x 5 cm)
SYMMETRY = ["left", "bottom"]                   # the lines x = 0 and y = 0
X = [H * k for k in range(CELLS_PER_SIDE + 1)]
N = M = CELLS_PER_SIDE


def plate(with_rod: bool) -> dict:
    """The certificate, with the average flux in the fuel as its goal."""
    cells = [[not (with_rod and i < CHANNEL and j < CHANNEL) for j in range(M)]
             for i in range(N)]
    U = plate_fem(a=D, f=SOURCE, c=SIGMA_A, x=X, y=X, cells=cells, insulated=SYMMETRY)
    cert = plate_error_certificate(a=D, f=SOURCE, c=SIGMA_A, x=X, y=X, U=U, cells=cells,
                                   insulated=SYMMETRY)
    area = H * H * sum(map(sum, cells))
    weight = [[[[1 / area]] if cells[i][j] else [] for j in range(M)] for i in range(N)]
    return plate_goal(cert, weight)


def frac(r: dict) -> F:
    """A fraction from the certificate's {num, den}."""
    return F(r["num"], r["den"])


def rat(v: F) -> dict:
    """A fraction as {num, den}."""
    return {"num": v.numerator, "den": v.denominator}


GOOD = {"plate_rod_channel": plate(with_rod=True),
        "plate_rod_channel_no_rod": plate(with_rod=False)}
# Claim that, with the rod, the average is within 1 % of its value without the rod: refused.
_g = GOOD["plate_rod_channel_no_rod"]["goal"]
_no_rod = (frac(_g["lo"]) + frac(_g["hi"])) / 2
_claim = json.loads(json.dumps(GOOD["plate_rod_channel"]))
_claim["goal"]["lo"] = rat(_no_rod * F(99, 100))
_claim["goal"]["hi"] = rat(_no_rod * F(101, 100))
BAD = {"plate_rod_channel_ignores_rod": _claim}


def main() -> int:
    for name, label in (("plate_rod_channel", "with the rod"),
                        ("plate_rod_channel_no_rod", "without the rod")):
        g = GOOD[name]["goal"]
        print(f"average flux in the fuel, {label:15s} proved range: "
              f"[{float(frac(g['lo'])):.3f}, {float(frac(g['hi'])):.3f}] n/cm²/s")
    print()
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:45s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                if not name.endswith("_no_rod"):     # only used to make the claim above
                    (out / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
