#!/usr/bin/env python3
"""Do the beams and braces of a small steel frame give way before anything brittle?

An invented frame (all data invented, not from any code; kN and m): a beam of 6 m between two
columns, and a diagonal brace in the next bay. The chosen fuses are the plastic hinges at the
two beam ends (bending strength 300 kNm) and the brace (800 kN in tension, 450 kN in
compression, where it buckles). The overstrength factor, 1.25 here, is a project choice; a real
check takes it from the code that applies, cited by issuer, edition and clause.

The protected parts and their demands, from the equilibrium of free bodies:

* the beam's shear: `(M_left + M_right) / 6` plus 90 kN from gravity; shear strength 230 kN;
* the column at the left joint: the moment of the left hinge; strength 420 kNm;
* the brace's end connection: the brace force; strength 1050 kN in tension, 600 kN in
  compression;
* the foundation under the brace: its vertical share, 3/5 of the brace force, plus 150 kN of
  gravity; strength 800 kN up and 500 kN down (as magnitudes);
* the left column under axial force and bending together: its axial force `N` (compression
  positive) is 3/5 of the brace force plus 400 kN of gravity, its moment `M` that of the left
  hinge; `(N, M)` must stay in an invented polygon, `N + 4 |M| <= 3000` and `N >= -800` (a real
  one comes from the column's interaction domain, as given by a code or by `rc-interaction`).

The certificate claims that each part holds whatever the fuses carry up to their overstrength.

A second certificate checks a column the way many seismic codes do, by amplifying the seismic
part of its demand: `N = N_gravity + k · Ω · N_seismic`, where `Ω` is the smallest ratio of
strength to design force over the braces of the storey (`(R - F0) / F`, the brace's strength
`R` less its gravity force `F0`, over its design force `F`), with a lower limit on `Ω` and an
upper limit on the amplification. Its factors (`k = 1.1`, `Ω >= 1`, at most 3) are invented
here; a real check takes them from the code, cited by issuer, edition and clause. A third checks
the parts only at one state of the fuses, the intended mechanism (a weaker claim, said so in
the report).

A fourth uses a linear constraint on the fuse forces. Two braces of a storey share a footing,
which takes the vertical components of both, `3/5 (B1 + B2)` plus 150 kN of gravity. Each brace
alone may reach its overstrength, but together they carry the storey shear, `4/5 (B1 + B2)`,
which the analysis bounds by 900 kN either way (an assumption the certificate states: forces
that break it are not covered). Over every combination of brace forces the footing would need
1350 kN; with the constraint, at most 825 kN, which the multipliers of the constraint (found by
a linear program, checked exactly) prove.

Usage:
    python3 capacity_design.py            # build, check, print a summary
    python3 capacity_design.py --write    # also refresh examples/certificates/

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, capacity_design, capacity_design_certificate, check,
                         interaction_parts)

FUSES = [
    {"name": "beam left hinge", "strength": 300},
    {"name": "beam right hinge", "strength": 300},
    {"name": "brace", "strength": 800, "reverse": 450},
]
PARTS = [
    {"name": "beam shear", "demand": [("beam left hinge", F(1, 6)), ("beam right hinge", F(1, 6))],
     "other": 90, "strength": 230},
    {"name": "left column", "demand": [("beam left hinge", 1)], "strength": 420},
    {"name": "brace connection", "demand": [("brace", 1)], "strength": 1050, "reverse": 600},
    {"name": "brace foundation", "demand": [("brace", F(3, 5))], "other": 150,
     "strength": 800, "reverse": 500},
] + interaction_parts("left column N-M", [("brace", F(3, 5))], [("beam left hinge", 1)],
                      [(1, 4, 3000), (1, -4, 3000), (-1, 0, 800)], axial_other=400)
OVERSTRENGTH = F(5, 4)


def main() -> int:
    for r in capacity_design(FUSES, PARTS, OVERSTRENGTH):
        print(f"{r['name']:18s} demand {float(r['lower']):8.1f} to {float(r['upper']):8.1f}"
              f"  {'holds' if r['holds'] else 'FAILS FIRST'}")
    good = capacity_design_certificate(FUSES, PARTS, OVERSTRENGTH)
    weak = copy.deepcopy(good)  # a beam weaker in shear: it fails before the hinges form
    weak["parts"][0]["strength"] = 200
    nominal = copy.deepcopy(good)  # the connection sized for the nominal brace strength only
    nominal["parts"][2]["strength"] = 900
    small = copy.deepcopy(good)  # a column domain too small for the hinge and the brace
    small["parts"][4]["strength"] = 2400
    # amplified: two braces of the storey, design forces 600 and 640 kN (10 from gravity on the
    # second), so Ω = min(800 / 600, (800 - 10) / 640) = 1.234...; the column's axial force,
    # 400 kN from gravity and 500 kN from the seismic design action, amplified by 1.1 · Ω
    braces = [{"name": "brace 2", "strength": 800, "reverse": 450}]
    group = {"name": "storey 1 braces", "factor": F(11, 10), "omegaMin": 1, "cap": 3,
             "fuses": [{"fuse": "brace", "force": 600},
                       {"fuse": "brace 2", "force": 640, "offset": 10}],
             "parts": [{"part": "column axial", "base": 400, "load": 500}]}
    column = {"name": "column axial", "demand": [], "strength": 1200, "reverse": 300}
    amplified = capacity_design_certificate(FUSES + braces, PARTS + [column], OVERSTRENGTH,
                                            amplified=[group])
    thin = copy.deepcopy(amplified)  # a column sized for the design action without Ω
    thin["parts"][-1]["strength"] = "1000"
    # states: the shear of a lighter beam checked only at the mechanism, both hinges at 300
    light = [dict(p, strength=190) if p["name"] == "beam shear" else p for p in PARTS]
    mechanism = {"name": "sway mechanism",
                 "forces": {"beam left hinge": 300, "beam right hinge": -300, "brace": 800}}
    states = capacity_design_certificate(FUSES, light, OVERSTRENGTH, states=[mechanism])
    # constraints: two braces of the storey share a footing; their storey shear is bounded
    pair = [{"name": "brace 1", "strength": 800, "reverse": 450},
            {"name": "brace 2", "strength": 800, "reverse": 450}]
    footing = [{"name": "shared footing", "demand": [("brace 1", F(3, 5)), ("brace 2", F(3, 5))],
                "other": 150, "strength": 850, "reverse": 550}]
    shear = [{"name": "storey shear", "terms": [("brace 1", F(4, 5)), ("brace 2", F(4, 5))],
              "lower": -900, "upper": 900}]
    storey = capacity_design_certificate(pair, footing, OVERSTRENGTH, constraints=shear)
    box = capacity_design_certificate(pair, footing, OVERSTRENGTH)
    # the same storey in columns (matrices, which large designs can put in array files)
    columns = capacity_design_certificate(pair, footing, OVERSTRENGTH, constraints=shear,
                                          columns=True)
    # multipliers too small: not proved with these multipliers ("outcome": "not-proved")
    weak_y = [dict(footing[0], multipliers={"upper": [("storey shear", F(1, 4))]})]
    weak_mult = capacity_design_certificate(pair, weak_y, OVERSTRENGTH, constraints=shear)
    GOOD = {"capacity_design_frame": good, "capacity_design_amplified": amplified,
            "capacity_design_mechanism": states, "capacity_design_storey": storey,
            "capacity_design_storey_columns": columns}
    BAD = {"capacity_design_beam_shear": weak, "capacity_design_connection": nominal,
           "capacity_design_column_domain": small, "capacity_design_amplified_column": thin,
           "capacity_design_storey_unconstrained": box,
           "capacity_design_storey_weak_multipliers": weak_mult}
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else res.outcome + ': ' + str(res.error)}")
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
