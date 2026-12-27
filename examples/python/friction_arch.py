#!/usr/bin/env python3
"""How thin can a stone arch without mortar be before it falls? A semicircular arch of rigid
stones under its own weight, checked on both sides of the limit.

The middle circle of the arch has radius 1. The stones are equal wedges with straight edges, and
each joint can press and rub (Coulomb friction) but not pull. With enough friction the thinnest
arch of infinitely many stones has a thickness of 0.10748 times the radius (Cocchetti and Rizzi,
J. Optim. Theory Appl. 187, 2020, https://doi.org/10.1007/s10957-020-01772-0). With 61 stones the
certificates below bracket the limit next to this value.

The stones do not break here and the stone has no weak side: the classical assumptions for
masonry. Forces that balance show that the arch can stand; see docs/kinds/friction-contact.md for
what this does not show.

Usage:
    python3 friction_arch.py            # build, check, print a summary
    python3 friction_arch.py --write    # also refresh examples/certificates/

Needs NumPy and SciPy (the linear program).

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import copy
import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, Contact, check, friction_contact_certificate,
                         friction_limits)


def corner(radius, i, n):
    """The point at the angle ``π i / n`` on a circle, to 6 decimals. Decimals with one common
    denominator keep the exact forces short along the chain of stones."""
    angle = math.pi * i / n
    return tuple(F(round(float(radius) * f(angle) * 10**6), 10**6) for f in (math.cos, math.sin))


def centroid(corners):
    """Area and centroid of a polygon."""
    area = x = y = F(0)
    for (x0, y0), (x1, y1) in zip(corners, corners[1:] + corners[:1]):
        k = x0 * y1 - x1 * y0
        area, x, y = area + k / 2, x + (x0 + x1) * k / 6, y + (y0 + y1) * k / 6
    return abs(area), (x / area, y / area)


def arch(stones, thickness, mu, extra=0):
    """A semicircular arch. ``extra`` is a load on the crown, in weights of the arch."""
    inner, outer = 1 - F(thickness) / 2, 1 + F(thickness) / 2
    cuts = [(corner(inner, i, stones), corner(outer, i, stones)) for i in range(stones + 1)]
    names = [f"stone {i + 1}" for i in range(stones)]
    joints, weights, total = [], [], F(0)
    for i, (p, q) in enumerate(cuts):
        across = (p[1] - q[1], q[0] - p[0])                 # at right angles to the joint
        if i < stones:                                      # the normal points into stone i
            joints.append(Contact(f"joint {i}", names[i], across, mu, [p, q],
                                  other=names[i - 1] if i else None))
        else:
            joints.append(Contact(f"joint {i}", names[-1], (-across[0], -across[1]), mu, [p, q]))
    for i in range(stones):
        (p, q), (r, s) = cuts[i], cuts[i + 1]
        area, middle = centroid([p, q, s, r])
        weights.append((names[i], middle, (0, -area)))
        total += area
    cases = {"own weight": weights}
    if extra:
        crown = names[stones // 2]
        cases["and a load on the crown"] = weights + [(crown, (0, outer), (0, -extra * total))]
    return friction_contact_certificate(names, joints, cases)


def main() -> int:
    stands, falls = arch(9, F(3, 20), F(3, 5), extra=F(1, 5)), arch(9, F(9, 100), F(3, 5))
    thin = copy.deepcopy(stands)
    thin["cases"][0]["loads"].pop()                         # a stone without its weight
    GOOD = {"friction_contact_arch": stands, "friction_contact_arch_falls": falls}
    BAD = {"friction_contact_arch_weight": thin}
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = [r.verdict for r in results[:2]] == ["can-balance", "cannot-balance"]
    for name, res in zip(names, results):
        print(f"{name:44s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    low, high, a, b = friction_limits(lambda t: arch(61, t, 1), F(8, 100), F(13, 100), steps=6)
    last = check([a, b])
    ok_all &= [r.verdict for r in last] == ["cannot-balance", "can-balance"]
    print(f"\n61 stones: the least thickness is between {float(low):.4f} and {float(high):.4f}"
          " times the radius")
    low, high, a, b = friction_limits(lambda mu: arch(61, F(30, 100), mu), F(1, 10), 1, steps=8)
    print(f"a thick arch slides on its supports below a friction coefficient between "
          f"{float(low):.3f} and {float(high):.3f}")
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
