#!/usr/bin/env python3
"""Verification and validation of a cardiac electrophysiology solver.

Code verification: a small finite-difference monodomain solver (explicit Euler, central
differences, zero-flux boundaries by mirror nodes) solves the FDA 1D test problem (FDA/CDRH,
*Verification Test Problems Cardiac Electrophysiology Modeling Software*, 2023) up to t = 1 on
four grids. The checker computes the exact solution itself and finds second-order convergence. A
copy of the solver with a first-order boundary condition, a classic mistake, is caught.

Validation: the action potential durations of a virtual cohort are compared with measurements
by the area metric. Credibility: a maturity assessment (PCMM) cites both certificates as its
evidence. These data and scores are invented.

Usage:
    python3 cardiac_verification.py            # build, check, print a summary
    python3 cardiac_verification.py --write    # also refresh examples/certificates/

Question: Does a cardiac solver converge to the exact solution at its formal order?
Topic: Biotechnology and health
"""

from __future__ import annotations

import json
import math
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, area_metric, area_metric_certificate,
                         cardiac_ep_certificate, check, fda_exact_v, pcmm_certificate)

#: FDA 2023, Section 3.1.1: surface-to-volume ratio, capacitance, conductivity, cell parameter.
CHI, CM, SIGMA, BETA = 3.0, 2.0, 1.1 / math.pi ** 2, -1.1
T_END = 1.0


def solve(n: int, mirror: bool = True) -> list[float]:
    """V at t = 1 on the nodes i / n, explicit Euler with dt = h² / 2 (stable: the limit of the
    diffusion is about 27 h²). Zero flux by a mirror node (second order), or, with
    ``mirror=False``, by copying the boundary value (first order: the mistake)."""
    h = 1 / n
    steps = 2 * n * n
    dt = T_END / steps
    xs = [i * h for i in range(n + 1)]
    v = [math.cos(math.pi * x) for x in xs]
    u1 = [1 + x + math.cos(math.pi * x) for x in xs]
    u2 = [(1 + x) ** -0.5 for x in xs]
    for _ in range(steps):
        left = v[1] if mirror else v[0]
        right = v[n - 1] if mirror else v[n]
        ext = [left] + v + [right]
        lap = [(ext[i] - 2 * ext[i + 1] + ext[i + 2]) / h ** 2 for i in range(n + 1)]
        nv, nu1, nu2 = [], [], []
        for i in range(n + 1):
            w = u1[i] - v[i]
            iion = -(CM / 2) * w * u2[i] ** 2 * v[i] + BETA * v[i] / CHI
            nv.append(v[i] + dt * (SIGMA * lap[i] / CHI - iion) / CM)
            nu1.append(u1[i] + dt * (w * w * u2[i] ** 2 + 0.5 * w * u2[i] ** 2 * v[i]))
            nu2.append(u2[i] + dt * (-w * u2[i] ** 3))
        v, u1, u2 = nv, nu1, nu2
    return v


GRIDS = [8, 16, 32, 64]


def convergence(mirror: bool = True, solver: str = "explicit finite differences"):
    """The certificate of the four grids."""
    levels = []
    for n in GRIDS:
        values = [float(f"{x:.12g}") for x in solve(n, mirror)]
        levels.append((f"1/{n}", [[f"{i}/{n}" for i in range(n + 1)]], values))
    return cardiac_ep_certificate(problem="monodomain-1d", time=1, levels=levels, formal_order=2,
                                  tolerance="0.1", solver=solver)


#: Action potential duration at 90% repolarisation (ms): a virtual cohort and measurements.
#: Invented.
APD_MODEL = [262, 271, 248, 280, 266, 259, 275, 253, 269, 284, 257, 264]
APD_DATA = [258, 270, 281, 249, 266, 273, 262, 277]


def apd(max_area=15):
    """The area between the two distributions is at most ``max_area`` ms."""
    return area_metric_certificate(model=APD_MODEL, data=APD_DATA, max_area=max_area,
                                   quantity="APD90", units="ms")


def maturity(required=("1", "1", "2", "1", "1", "0.5")):
    """A PCMM assessment of the effort, in the order of the six elements. Invented scores."""
    return pcmm_certificate(application="action potential duration of a virtual cohort",
                            assessed=["1", "1.5", "2", "1", "1", "0.5"], required=list(required),
                            evidence=[(3, "valid_cardiac_ep_convergence.json"),
                                      (5, "valid_area_metric_apd.json")])


GOOD = {"cardiac_ep_convergence": convergence(), "area_metric_apd": apd(),
        "pcmm_cardiac": maturity()}
BAD = {"cardiac_ep_convergence_boundary": convergence(mirror=False, solver="first-order flux"),
       "area_metric_apd_strict": apd(max_area=2),
       "pcmm_cardiac_short": maturity(required=("1", "2", "2", "2", "2", "2"))}


def main() -> int:
    for n in GRIDS:
        err = max(abs(a - fda_exact_v(T_END, [i / n])) for i, a in enumerate(solve(n)))
        print(f"n = {n:3d}: largest nodal error {err:.3e}")
    print(f"APD area metric: {float(area_metric(APD_MODEL, APD_DATA)):.3f} ms\n")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:46s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
