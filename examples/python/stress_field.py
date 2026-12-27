#!/usr/bin/env python3
"""Is every point of a finite element result strong enough, for every combination of loads?

Two parts, both checked for every value of the load factors in their ranges, not only for the
combinations that a program computed.

**A shaft, by hand.** At the surface of a round shaft, bending gives a normal stress of 130 MPa and
torsion a shear stress of 80 MPa; the torque may have any value from full forward to full
reverse (factor from -1 to 1). By hand:

* von Mises: √(130² + 3 · 80²) = √(16900 + 19200) = √36100 = 190 MPa, within 200 MPa;
* Tresca: √(130² + 4 · 80²) = √42500 ≈ 206.2 MPa, above 200 MPa: refused.

**A plate with a round hole**, pulled along x and along y with 100 MPa each. The stresses come here
from Kirsch's solution for a wide plate, at points on rings around the hole, in place of a
finite element program; they are stored in NumPy files. Pulled both ways at once, the edge of the
hole carries 2 · 100 = 200 MPa, and a program that computes only that combination sees no more.
But the two loads vary independently here, each from -1 to 1. With one pulling and the other
pushing, the edge carries 3 · 100 + 100 = 400 MPa. Results:

* accepted with a limit of 450 MPa: the peak is 400 MPa, at the edge of the hole;
* refused with a limit of 355 MPa, although the combination (1, 1) alone is accepted;
* refused: one byte of a file changed.

Usage:
    python3 stress_field.py            # build, check, print a summary
    python3 stress_field.py --write    # also refresh examples/certificates/

Question: Is every point of my finite element result strong enough, for every load combination?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import json
import math
import sys
import tempfile
from pathlib import Path

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, stress_field_certificate, stress_field_peak

PLANE = ("xx", "yy", "xy")
BENDING, TORSION = 130, 80             # MPa at the surface of the shaft
PULL = 100.0                           # MPa on the plate, along each direction
RADIUS, RINGS, AROUND = 10.0, 12, 48   # mm; rings of points from the hole to 4 radii


def kirsch(x, y):
    """Stresses ``xx, yy, xy`` of a wide plate with a hole, pulled along x by ``PULL``."""
    r, t = math.hypot(x, y), math.atan2(y, x)
    a = (RADIUS / r) ** 2
    rr = PULL / 2 * ((1 - a) + (1 - 4 * a + 3 * a * a) * math.cos(2 * t))
    tt = PULL / 2 * ((1 + a) - (1 + 3 * a * a) * math.cos(2 * t))
    rt = -PULL / 2 * (1 + 2 * a - 3 * a * a) * math.sin(2 * t)
    c, s = math.cos(t), math.sin(t)
    return [rr * c * c + tt * s * s - 2 * rt * s * c, rr * s * s + tt * c * c + 2 * rt * s * c,
            (rr - tt) * s * c + rt * (c * c - s * s)]


POINTS = [(r * math.cos(t), r * math.sin(t)) for i in range(RINGS + 1) for j in range(AROUND)
          for r, t in [(RADIUS * (1 + 3 * i / RINGS), 2 * math.pi * j / AROUND)]]
ALONG_X = [kirsch(x, y) for x, y in POINTS]
# along y: the same solution, with x and y exchanged
ALONG_Y = [[yy, xx, xy] for xx, yy, xy in (kirsch(y, x) for x, y in POINTS)]
IDS = [1000 + k for k in range(len(POINTS))]


def shaft(criterion, limit):
    cases = {"bending": [[BENDING, 0, 0]], "torsion": ([[0, 0, TORSION]], (-1, 1))}
    return stress_field_certificate(criterion, cases, limit=limit, components=PLANE, unit="MPa",
                                    name="surface of a shaft")


def plate(limit, factors, directory):
    cases = {"along x": (ALONG_X, factors), "along y": (ALONG_Y, factors)}
    return stress_field_certificate("von-mises", cases, limit=limit, components=PLANE, ids=IDS,
                                    unit="MPa", name="plate with a hole", directory=directory,
                                    folder="arrays/plate_hole")


def certificates(directory):
    good = {"shaft": shaft("von-mises", 200), "plate_hole": plate(450, (-1, 1), directory),
            "plate_hole_together": plate(355, None, directory)}
    bad = {"shaft_tresca": shaft("tresca", 200), "plate_hole_355": plate(355, (-1, 1), directory)}
    changed = plate(450, (-1, 1), directory)
    changed["cases"][0]["stress"]["sha256"] = "0" * 64
    bad["plate_hole_changed_file"] = changed
    return good, bad


def main() -> int:
    use, point, factors = stress_field_peak(
        "von-mises", {"along x": (ALONG_X, (-1, 1)), "along y": (ALONG_Y, (-1, 1))},
        components=PLANE, limit=450)
    print(f"estimate in floating point: {use * 450:.3f} MPa at point {IDS[point]}, {factors}")
    write = "--write" in sys.argv
    with tempfile.TemporaryDirectory() as tmp:
        folder = ENGLIB_HOME / "examples" / "certificates" if write else Path(tmp)
        good, bad = certificates(folder)
        results = check(list(good.values()) + list(bad.values()), base=folder)
    ok_all = True
    for name, res in zip(list(good) + [f"(refused) {k}" for k in bad], results):
        print(f"{name:34s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(refused)")
    if write:
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (folder / f"{prefix}_stress_field_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {folder.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
