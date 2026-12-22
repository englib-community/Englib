#!/usr/bin/env python3
"""Is a two-storey frame in three dimensions in balance, and is every member strong enough?

All designs and numbers are invented (no design code is applied). Units: kN and m.

The frame has four columns on a 6 m by 5 m plan, two floors 3.5 m apart and a beam on each side
of each floor. It carries a vertical load at every floor node, a wind load along x, and a small
twisting moment where a heavy machine sits. ``space_frame_certificate`` computes the elastic
state and makes every member and every node balance exactly; the Lean checker then proves the
balance of the whole frame and the strength of every member everywhere along it (axial force,
both shears, torque and both bending moments, in the member's own axes).

The same certificate can be made from the member end forces of another program
(``forces=``): here they are the ones found by the first certificate, as floats.

Usage:
    python3 space_frame.py            # build, check, print a summary
    python3 space_frame.py --write    # also refresh examples/certificates/

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import json
import sys
from copy import deepcopy
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import read_fraction, ENGLIB_HOME, SpaceMember, check, space_frame_certificate

PLAN_X, PLAN_Y, STOREY = 6, 5, F(7, 2)
FLOOR_LOAD = 60        # kN at every floor node
WIND = 8               # kN along x at every node of the windward side
MACHINE_TWIST = 2      # kNm about z at one roof node


# With ``orient`` along the web of an I-section, e₂ is the weak axis and e₃ = d × e₂ the
# strong one: the stiffer and stronger bending is about e₃.

def column(u, v):
    """An invented steel column, web along y."""
    return SpaceMember(u, v, (0, 1, 0), ea=2500000, gj=80, ei2=10000, ei3=29000,
                       axial=2800, shear2=500, shear3=500, torsion=10, bending2=140,
                       bending3=300)


def beam(u, v, bending3=180):
    """An invented steel beam, web vertical."""
    return SpaceMember(u, v, (0, 0, 1), ea=1500000, gj=30, ei2=1500, ei3=17000,
                       axial=1700, shear2=350, shear3=350, torsion=6, bending2=60,
                       bending3=bending3)


def frame(bending3=180, fixed=True, forces=None):
    plan = [(0, 0), (PLAN_X, 0), (PLAN_X, PLAN_Y), (0, PLAN_Y)]
    coords = [(x, y, STOREY * level) for level in range(3) for x, y in plan]
    members = [column(4 * level + i, 4 * level + 4 + i) for level in range(2) for i in range(4)]
    members += [beam(4 * level + i, 4 * level + (i + 1) % 4, bending3)
                for level in (1, 2) for i in range(4)]
    loads = {}
    for node in range(4, 12):
        windward = node % 4 in (0, 3)
        loads[node] = [WIND if windward else 0, 0, -FLOOR_LOAD, 0, 0, 0]
    loads[10][5] = MACHINE_TWIST
    flags = [True] * 6 if fixed else [True] * 3 + [False] * 3
    supports = {i: flags for i in range(4)}
    return space_frame_certificate(coords, members, loads, supports, forces=forces)


def as_floats(cert):
    """Each member's twelve end forces, as another program would give them."""
    val = lambda a: [float(read_fraction(x)) for x in a]
    return [[*val(m["f"]), *val(m["ms"]), *[-x for x in val(m["f"])], *val(m["me"])]
            for m in cert["members"]]


def changed(cert, path, value):
    """A copy of a certificate with one entry changed."""
    c = deepcopy(cert)
    at = c
    for k in path[:-1]:
        at = at[k]
    at[path[-1]] = value
    return c


def main() -> int:
    fixed = frame()
    good = {"space_frame_fixed": fixed, "space_frame_pinned": frame(fixed=False),
            "space_frame_from_forces": frame(forces=as_floats(fixed))}
    one = 1
    bad = {
        "space_frame_weak_beams": frame(bending3=15),
        "space_frame_moment": changed(fixed, ("members", 0, "ms", 1), one),
        "space_frame_bound": changed(fixed, ("members", 8, "bound3"), one),
        "space_frame_orient": changed(fixed, ("members", 8, "orient"), [one, one, one]),
        "space_frame_support": changed(fixed, ("supports", 0, "restrained"),
                                       [True] * 5 + [False]),
    }
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(should fail) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:42s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
