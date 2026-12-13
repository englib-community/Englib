#!/usr/bin/env python3
"""Is this mesh fine enough? A proved bound on the error of a finite element torsion model.

A steel bar with an angle (L-shaped) cross-section is twisted. Each leg is 60 mm long and 20 mm
thick. Prandtl's stress function φ describes the shear stresses in the section: they are its
slopes. It solves −Δφ = 2 (for a unit rate of twist times the shear modulus), with φ = 0 on the
outline. The torsion constant is J = ∫ |∇φ|² (mm⁴).

Linear finite elements on triangles give φ on two meshes:
* coarse: squares of 5 mm, each cut into two triangles (160 triangles);
* fine: squares of 2.5 mm (640 triangles).

Results (the error is measured in energy, ∫ |∇φ − ∇φ_h|², and shown as a percentage of the same
measure of the computed φ_h, whose square is the computed torsion constant):
* proved: coarse mesh, error at most about 43 %; fine mesh, at most about 23 %. This holds for
  the true φ, whatever it is, although its slope (the stress) grows without limit at the sharp
  inner corner.
* refused: a claim that the coarse mesh is good to 20 %.

Two numbers an engineer wants, each with a proved range (a quantity of interest, `goal`):
* the torsion constant J = 2 ∫ φ (mm⁴), on the fine mesh;
* the average shear stress ∂φ/∂y over the squares within 5 mm of the sharp inner corner (per
  unit of shear modulus times rate of twist), on the fine mesh. The stress at the corner point
  itself has no upper limit, so no check can bound it; its average over an area is finite.
* refused: a claim that this average is known to ±5 on the coarse mesh.

A real angle has a rounded inner corner (a fillet), and its peak stress is not bounded by these
checks. This says nothing about a real bar or its safety.

Usage:
    python3 tri_angle_torsion.py            # build, check, print a summary
    python3 tri_angle_torsion.py --write    # also refresh examples/certificates/

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, tri_error_certificate, tri_fem, tri_goal, tri_grid
from englib_cert.tri import _jq, tri_energy, tri_goal_estimate

LEG = 60          # mm, length of each leg
THICK = 20        # mm, thickness of each leg
MESHES = {"coarse": F(5), "fine": F(5, 2)}    # mm, size of the squares
NEAR = 5          # mm, the average stress is taken over the squares this close to the corner


def model(h):
    """The mesh and the boundary of the angle section, with squares of size ``h``."""
    lines = [h * i for i in range(int(LEG / h) + 1)]
    nodes, triangles, outline = tri_grid(lines, lines,
                                         lambda i, j: lines[i] < THICK or lines[j] < THICK)
    return dict(nodes=nodes, triangles=triangles, a=1, f=2, fixed=outline)


def corner_weight(m):
    """``1 / area`` on the triangles within ``NEAR`` of the inner corner, 0 elsewhere: the
    weight on ∂φ/∂y whose integral is the average there."""
    nodes, tris = m["nodes"], m["triangles"]
    near = [k for k, t in enumerate(tris)
            if all(abs(nodes[n][0] - THICK) <= NEAR and abs(nodes[n][1] - THICK) <= NEAR
                   for n in t)]
    area = sum(F(_jq(*[nodes[n] for n in tris[k]]), 2) for k in near)
    return [1 / area if k in near else 0 for k in range(len(tris))]


def frac(r: dict) -> F:
    """A fraction from the certificate's {num, den}."""
    return F(r["num"], r["den"])


def rat(v: F) -> dict:
    """A fraction as {num, den}."""
    return {"num": v.numerator, "den": v.denominator}


GOOD = {}
SIZE = {}
PLAIN = {}
for _name, _h in MESHES.items():
    _m = model(_h)
    PLAIN[_name] = (_m, tri_error_certificate(U=tri_fem(**_m), **_m))
    SIZE[_name] = math.sqrt(tri_energy(PLAIN[_name][1]))
GOOD["tri_angle_torsion_coarse"] = PLAIN["coarse"][1]
# The fine mesh, with the torsion constant J = ∫ 2 φ as its goal.
GOOD["tri_angle_torsion_fine"] = tri_goal(PLAIN["fine"][1], weight=2)
# The fine mesh, with the average of ∂φ/∂y near the inner corner as its goal.
GOOD["tri_angle_torsion_corner"] = tri_goal(PLAIN["fine"][1],
                                            weight_y=corner_weight(PLAIN["fine"][0]))
# Claim: the coarse mesh is good to 20 % (of the size of its computed φ). Refused.
_claim = json.loads(json.dumps(PLAIN["coarse"][1]))
_claim["tol"] = rat(F(SIZE["coarse"] * 0.20).limit_denominator(10 ** 9))
# Claim: on the coarse mesh, the corner average is known to ±5. Refused (about ±11 is proved).
_corner = tri_goal(PLAIN["coarse"][1], weight_y=corner_weight(PLAIN["coarse"][0]))
_mid, _ = tri_goal_estimate(_corner)
_corner["goal"]["lo"], _corner["goal"]["hi"] = rat(_mid - 5), rat(_mid + 5)
BAD = {"tri_angle_torsion_coarse_twenty_percent": _claim,
       "tri_angle_torsion_coarse_corner_five": _corner}


def main() -> int:
    for name in MESHES:
        tol = float(frac(PLAIN[name][1]["tol"]))
        print(f"{name:6s} mesh: {len(PLAIN[name][1]['triangles'])} triangles, "
              f"computed ∫ |∇φ_h|² = {SIZE[name] ** 2:9.0f} mm⁴, proved error at most "
              f"{tol:6.1f} ({100 * tol / SIZE[name]:4.1f} % of {SIZE[name]:.1f})")
    g = GOOD["tri_angle_torsion_fine"]["goal"]
    print(f"fine mesh: torsion constant J = 2 ∫ φ in [{float(frac(g['lo'])):.0f}, "
          f"{float(frac(g['hi'])):.0f}] mm⁴")
    g = GOOD["tri_angle_torsion_corner"]["goal"]
    print(f"fine mesh: average ∂φ/∂y within {NEAR} mm of the inner corner in "
          f"[{float(frac(g['lo'])):.2f}, {float(frac(g['hi'])):.2f}]")
    print()
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:55s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
