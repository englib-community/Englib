#!/usr/bin/env python3
"""Can a screw loosen by itself, and does a block stay between two walls? The first has a clear
answer; the second shows what statics of rigid bodies cannot decide. All data are invented.

Screw: a square thread is a slope wound around a cylinder. Unwound, a turn is a block on a slope of
1 / 10 (lead over circumference) that carries the axial load, here 1015 N, with a friction
coefficient of 0.15. The slope is less than the coefficient, so the screw does not turn back by
itself (it is self-locking). By hand, the force around the thread that loosens it is
1015 × (0.15 - 0.1) / (1 + 0.15 × 0.1) = 50 N.

Block between two walls: a block of 100 N touches a wall on each side, with nothing under it. If
the walls squeeze it with 200 N, a friction coefficient of 0.25 holds it: 2 × 0.25 × 200 = 100 N. So
forces that balance the block exist, and the certificate is right. But if the walls only touch the
block without squeezing it, it falls, and that also obeys every law of the model. The certificate
says "can-balance", never "stays".

Usage:
    python3 friction_wedged.py            # build, check, print a summary
    python3 friction_wedged.py --write    # also refresh examples/certificates/

Needs NumPy and SciPy (the linear program).

Topic: Machines and mechanical parts
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, Contact, check, friction_contact_certificate


def screw(around, slope=0.1, mu=0.15):
    """One turn of the thread under 1015 N, pushed around it with the forces ``around``."""
    thread = Contact("thread", "nut", normal=(-slope, 1), friction=mu, points=[(0, 0)])
    cases = {f"{abs(f)} N {'loosening' if f < 0 else 'tightening'}":
             [("nut", (0, 0), (f, -1015))] for f in around}
    return friction_contact_certificate(["nut"], [thread], cases)


def wedged(mu=0.25):
    """A block between two walls that carries its weight by friction only."""
    walls = [Contact("left wall", "block", (1, 0), mu, [(0, 0), (0, 2)]),
             Contact("right wall", "block", (-1, 0), mu, [(1, 0), (1, 2)])]
    return friction_contact_certificate(["block"], walls,
                                        {"weight": [("block", (0.5, 1), (0, -100))]})


def main() -> int:
    CERTS = {"friction_contact_screw": (screw([0, -50, 250]), "can-balance"),
             "friction_contact_screw_loosens": (screw([-51]), "cannot-balance"),
             "friction_contact_steep_screw": (screw([0], slope=0.2), "cannot-balance"),
             "friction_contact_between_walls": (wedged(), "can-balance"),
             "friction_contact_smooth_walls": (wedged(0), "cannot-balance")}
    results = check([c for c, _ in CERTS.values()])
    ok_all = True
    for (name, (_, expected)), res in zip(CERTS.items(), results):
        print(f"{name:34s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok and res.verdict == expected
    print("\nThe block between the walls can stay, if they squeeze it enough. Whether they do is "
          "not in\nthe data, so it is not in the answer.")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, (c, _) in CERTS.items():
            (out / f"valid_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
