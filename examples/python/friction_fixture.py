#!/usr/bin/env python3
"""Do the clamps hold a part while it is milled, for every direction of the cutting force? And can
three fingers of a robot hand resist every load? In space, with round friction cones. All data are
invented.

The part is a block of 120 × 80 × 40 mm on three supports, against two side stops and one end stop.
Two clamps press it down, and one pushes it into the corner. The cutting force is anywhere in a box
(up to 400 N along and across, 250 N up or down) and acts anywhere on the straight path of the
tool: its corners are 16 load cases, and the certificate covers everything between them.

Usage:
    python3 friction_fixture.py            # build, check, print a summary
    python3 friction_fixture.py --write    # also refresh examples/certificates/

Needs NumPy and SciPy (the linear programs).

Topic: Machines and mechanical parts
"""

from __future__ import annotations

import copy
import itertools
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, Contact, check, force_closure_certificate,
                         friction_contact_certificate, friction_limits)

# Newtons and millimetres. The block fills 0..120, 0..80, 0..40.
STEEL = 0.15
LOCATORS = [Contact("support 1", "part", (0, 0, 1), STEEL, [(20, 15, 0)]),
            Contact("support 2", "part", (0, 0, 1), STEEL, [(100, 15, 0)]),
            Contact("support 3", "part", (0, 0, 1), STEEL, [(60, 65, 0)]),
            Contact("side stop 1", "part", (0, 1, 0), STEEL, [(20, 0, 20)]),
            Contact("side stop 2", "part", (0, 1, 0), STEEL, [(100, 0, 20)]),
            Contact("end stop", "part", (1, 0, 0), STEEL, [(0, 40, 20)])]
WEIGHT = ("part", (60, 40, 20), (0, 0, -30))
PATH = [(10, 40, 40), (110, 40, 40)]                      # the tool goes from one to the other
CUT = [(-400, 400), (-400, 400), (-250, 250)]             # range of each component


def milling(clamp):
    """The part with ``clamp`` newtons on each of the two top clamps, half of it on the corner."""
    clamps = [("part", (30, 30, 40), (0, 0, -clamp)), ("part", (90, 30, 40), (0, 0, -clamp)),
              ("part", (120, 80, 20), (-clamp / 2, -clamp / 2, 0))]
    cases = {}
    for (i, point), force in itertools.product(enumerate(PATH), itertools.product(*CUT)):
        name = f"tool at {'start end'.split()[i]}, force {force}"
        cases[name] = [WEIGHT, *clamps, ("part", point, force)]
    return friction_contact_certificate(["part"], LOCATORS, cases)


def hand(fingers):
    """A jar of radius 4 cm held by fingers at three heights; the friction of rubber."""
    spots = [((4, 0, 1), (-1, 0, 0)), ((-2.4, 3.2, 0), (3, -4, 0)), ((-2.4, -3.2, 2), (3, 4, 0))]
    contacts = [Contact(f"finger {i + 1}", "jar", normal, 0.8, [point])
                for i, (point, normal) in enumerate(spots[:fingers])]
    return force_closure_certificate(["jar"], contacts, "jar")


def main() -> int:
    good, grasp, two = milling(2500), hand(3), hand(2)
    off = copy.deepcopy(good)
    off["cases"][0]["loads"][-1]["force"][0] = -401         # not the load of the forces given
    turned = copy.deepcopy(grasp)
    turned["contacts"][1]["normal"] = [-3, 4, 0]            # pointing out of the jar
    GOOD = {"friction_contact_fixture": good, "friction_contact_grasp": grasp,
            "friction_contact_two_fingers": two}
    BAD = {"friction_contact_fixture_force": off, "friction_contact_grasp_normal": turned}
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    expected = ["can-balance", "force-closure", "cannot-balance"]
    ok_all = [r.verdict for r in results[:3]] == expected
    for name, res in zip(names, results):
        print(f"{name:46s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    print("\nWith two fingers nothing stops the jar from turning about the line between them.")
    low, high, _, _ = friction_limits(milling, 500, 4500, steps=6)
    print(f"least force of the top clamps: between {float(low):.0f} and {float(high):.0f} N")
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
