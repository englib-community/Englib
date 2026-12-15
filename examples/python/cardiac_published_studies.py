#!/usr/bin/env python3
"""Solution verification on published cardiac grid studies, in exact fractions.

Pathmanathan and Gray, "Verification of computational models of cardiac electro-physiology",
Int. J. Numer. Meth. Biomed. Engng. 30 (2014) 525-544, report two grid studies of the Chaste
code, with each mesh half the previous one (r = 2):

* Table III: problem M-1D (an FDA test problem with an exact solution), quantity
  q = ||V||_{L∞(L2)}, exact value 1. The observed order tends to 2 and the grid convergence
  index (GCI) covers the true error.
* Table II: conduction velocity in a physiological 1D fibre, no exact solution. On the three
  coarsest meshes the results oscillate and the GCI rule of Oberkampf and Roy (2010, Table 8.1)
  does not apply; on the three finest, the observed order (about 1.47) is far from the formal
  one, so the factor of safety is 3.

The values are copied from the paper's tables (as published, rounded); the certificates claim
the GCI of each study. Each line of output is a certificate checked by Englib.

Usage:
    python3 cardiac_published_studies.py            # build, check, print a summary
    python3 cardiac_published_studies.py --write    # also refresh examples/certificates/

Question: Is the numerical error of a published cardiac result covered by its grid study?
Topic: Biotechnology and health
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, grid_convergence_certificate,
                         grid_convergence_index)

#: Table III, M-1D: q_h for h = 0.1, 0.05, 0.025 (coarse to fine). Exact value 1.
M1D = [F("0.95326"), F("0.98799"), F("0.99698")]
#: Table II, conduction velocity (cm/ms): h = 0.05, 0.025, 0.0125 cm (oscillating) ...
CV_COARSE = [F("0.073638"), F("0.079808"), F("0.077012")]
#: ... and h = 0.0015625, 0.00078125, 0.000390625 cm (the paper prints 0.0007813 and 0.0003906).
CV_FINE = [F("0.074505"), F("0.074455"), F("0.074437")]
#: Formal order of the spatial discretization (linear finite elements) for V.
FORMAL_V = 2
#: Formal order taken for the conduction velocity: the paper finds it "may be slowly converging
#: to 1"; with order 1 the GCI is the larger, more cautious one.
FORMAL_CV = 1


def gci(coarse_to_fine, formal, quantity, uncertainty=None):
    """A grid-convergence certificate, fine mesh first, claiming the GCI unless told."""
    return grid_convergence_certificate(solutions=list(reversed(coarse_to_fine)),
                                        refinement_ratio=2, formal_order=formal,
                                        uncertainty=uncertainty, quantity=quantity)


GOOD = {"grid_convergence_cardiac_m1d": gci(M1D, FORMAL_V, "||V|| of FDA problem M-1D"),
        "grid_convergence_cardiac_cv": gci(CV_FINE, FORMAL_CV, "conduction velocity (cm/ms)")}
BAD = {"grid_convergence_cardiac_cv_oscillating": gci(CV_COARSE, FORMAL_CV,
                                                      "conduction velocity (cm/ms)",
                                                      uncertainty=F(1, 100))}


def main() -> int:
    m1d = grid_convergence_index(list(reversed(M1D)), 2, FORMAL_V)
    cv = grid_convergence_index(list(reversed(CV_FINE)), 2, FORMAL_CV)
    print(f"M-1D: observed order {m1d['observed']:.3f} (paper: 1.951), case {m1d['case']}, "
          f"GCI {float(m1d['gci']):.3e}, true error {float(1 - M1D[-1]):.3e}")
    print(f"CV:   observed order {cv['observed']:.3f} (paper: 1.467), case {cv['case']}, "
          f"factor of safety {cv['fs']}, GCI {float(cv['gci']):.3e} cm/ms\n")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = float(1 - M1D[-1]) <= float(m1d["gci"])
    for name, res in zip(names, results):
        print(f"{name:52s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
