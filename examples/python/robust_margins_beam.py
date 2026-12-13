#!/usr/bin/env python3
"""How much margin does a beam have, and which input matters most? All data are invented.

A wooden shelf beam is fixed at one end and carries a load at the other. Its bending stress is
6 F L / (b h^2) (load F, length L, width b, height h; the usual formula for a rectangular
section). The limit is 10 MPa (invented). Each input has a range, as made and as used.

Proved (`margins: true`):
* the stress stays below the limit for every input in its range;
* how far it stays below, and how far each range could grow before the limit is reached;
* how much each input can change the stress over its range, biggest first (here the height h).

Refused, with a fix that passes the check: a beam whose height can be as low as 40 mm.

Usage:
    python3 robust_margins_beam.py            # build, check, print a summary
    python3 robust_margins_beam.py --write    # also refresh examples/certificates/

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

LOAD, LENGTH, WIDTH, HEIGHT = inp(0), inp(1), inp(2), inp(3)
STRESS = 6 * LOAD * LENGTH / (WIDTH * HEIGHT ** 2)   # bending stress at the fixed end (Pa)
LIMIT = 10_000_000                                    # allowed stress (Pa), invented


def beam(h_low=F(58, 1000)):
    """Load 400 to 500 N, length 0.45 to 0.5 m, width 45 to 46 mm, height h_low to 60 mm."""
    return robust_certificate(
        formula=STRESS, high=LIMIT, margins=True,
        inputs=[("load N", 400, 500), ("length m", F(45, 100), F(1, 2)),
                ("width m", F(45, 1000), F(46, 1000)), ("height m", h_low, F(60, 1000))])


GOOD = {"robust_margins_beam": beam()}
BAD = {"robust_margins_beam_thin": beam(h_low=F(40, 1000))}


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
