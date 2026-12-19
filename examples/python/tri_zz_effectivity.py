#!/usr/bin/env python3
"""How good is a Zienkiewicz–Zhu error estimate? Proved bounds on both sides of the true error.

Finite element programs often report an error *estimate* of the Zienkiewicz–Zhu kind: they smooth
the computed stresses into a continuous field σ* ("recovery") and report
η* = √(∫ |σ* − σ_h|²) in energy. It is cheap and often good, but it is not a bound: near a sharp
inner corner it can be far too low, and nothing in it says so. Its effectivity index is
θ = η* / (true error); a good estimate has θ near 1.

Englib proves the true error lies between two bounds computed exactly from the solution:
* above: a balanced flux (Prager–Synge), as in every `tri-error` certificate;
* below: a test function w (here the correction of quadratic and cubic bubbles); the weak form
  of the equation and the Cauchy–Schwarz inequality give the true error ≥ r / √N.
Then θ lies in [η* / upper, η* / lower] for the true solution, whatever it is.

The model: an angle (L-shaped) section twisted, Prandtl's stress function φ with −Δφ = 2 and φ = 0
on the outline (see tri_angle_torsion.py). Legs of 60 mm, 20 mm thick, linear triangles on squares
of 5 mm (160 triangles). The slope of φ (the stress) grows without limit at the inner corner.

Results:
* proved: the true error in energy lies between about 148 and 205 (the computed φ_h has size
  about 476 in the same measure);
* proved: the effectivity of the superconvergent patch recovery estimate (SPR) lies in about
  [0.80, 1.11];
* refused: a claim that this estimate is within 10 % of the true error (θ in [0.9, 1.1]): the
  bounds cannot prove it.

This says nothing about a real bar or its safety.

Usage:
    python3 tri_zz_effectivity.py            # build, check, print a summary
    python3 tri_zz_effectivity.py --write    # also refresh examples/certificates/

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, tri_error_certificate, tri_fem, tri_grid, tri_lower,
                         tri_recovered)
from englib_cert.tri import tri_energy

LEG = 60          # mm, length of each leg
THICK = 20        # mm, thickness of each leg
H = F(5)          # mm, size of the squares
CLAIM = (F(9, 10), F(11, 10))     # a claimed range of the effectivity, refused


def model(h):
    """The mesh and the boundary of the angle section, with squares of size ``h``."""
    lines = [h * i for i in range(int(LEG / h) + 1)]
    nodes, triangles, outline = tri_grid(lines, lines,
                                         lambda i, j: lines[i] < THICK or lines[j] < THICK)
    return dict(nodes=nodes, triangles=triangles, a=1, f=2, fixed=outline)


def frac(r: dict) -> F:
    """A fraction from the certificate's {num, den}."""
    return F(r["num"], r["den"])


def rat(v: F) -> dict:
    """A fraction as {num, den}."""
    return {"num": v.numerator, "den": v.denominator}


_m = model(H)
PLAIN = tri_error_certificate(U=tri_fem(**_m), **_m)
SIZE = math.sqrt(tri_energy(PLAIN))
GOOD = {"tri_angle_torsion_zz": tri_recovered(tri_lower(PLAIN), method="spr")}
_claim = json.loads(json.dumps(GOOD["tri_angle_torsion_zz"]))
_claim["recovered"]["effectivity"] = [rat(CLAIM[0]), rat(CLAIM[1])]
BAD = {"tri_angle_torsion_zz_ten_percent": _claim}


def main() -> int:
    c = GOOD["tri_angle_torsion_zz"]
    lo, hi = float(frac(c["lower"]["lo"])), float(frac(c["tol"]))
    t_lo, t_hi = (float(frac(v)) for v in c["recovered"]["effectivity"])
    print(f"{len(c['triangles'])} triangles, computed size of φ_h {SIZE:.1f}")
    print(f"proved: the true error lies in [{lo:.1f}, {hi:.1f}] "
          f"({100 * lo / SIZE:.1f} % to {100 * hi / SIZE:.1f} % of φ_h)")
    print(f"proved: the effectivity of the SPR estimate lies in [{t_lo:.3f}, {t_hi:.3f}]")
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
            for name, cert in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(cert) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
