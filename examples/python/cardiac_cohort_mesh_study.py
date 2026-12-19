#!/usr/bin/env python3
"""A mesh study over a cohort: is the mesh fine enough for every case, not just the first?

Galappaththige et al. (PLOS Comput. Biol. 18 (2022) e1010541, Section 3.1) ran four meshes for
each of 24 patient-specific heart models and found that the discretization error varied across
patients, with an outlier: a mesh study on one patient could accept a mesh that is too coarse
for another. They measured, against each patient's finest mesh, a normalised activation time
(a scalar) and the ECG (a signal, by the scaled infinity norm).

Here the "patients" are eight sheets of excitable tissue (20 x 7 mm, two-variable cell model of
the Aliev-Panfilov type, illustrative parameters) whose diffusion coefficients and anisotropy
differ, one of them with the slow conduction of a border zone. Each is run on three meshes
(0.5, 0.25 and 0.125 mm, the last the reference). Two quantities: the activation time of the far
corner divided by its distance to the stimulus (time units per mm, absolute error) and the
activation profile along the fibres (relative error, scaled infinity norm).

The certificates claim an error of at most 0.1 time units per mm for every case, and at most
5 % for the profile, on the 0.25 mm mesh: both hold, the border-zone case being the largest by
far (the report gives the coefficient of variation of the errors, above 2 because of it). On
the 0.5 mm mesh the first case alone meets the bound but the border-zone case does not: the
checker refuses, and says that a single-case study would have accepted that mesh. The diffusion
coefficients are large enough for the fronts to be resolved, if poorly, on 0.5 mm; with thinner
fronts the coarse mesh fails to propagate at all.

Usage:
    python3 cardiac_cohort_mesh_study.py            # simulate, check, print a summary
    python3 cardiac_cohort_mesh_study.py --write    # also refresh examples/certificates/

Question: Is my mesh fine enough for every patient of the cohort, not only the one I studied?
Topic: Biotechnology and health
"""

from __future__ import annotations

import json
import math
import random
import sys
from fractions import Fraction

import numpy as np

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, cohort_convergence_certificate, cohort_errors)

#: Sheet (mm), stimulated corner square (mm), time step and longest time (time units).
LX, LY, STIM, DT, T_END = 20.0, 7.0, 1.5, 0.01, 400.0
#: Two-variable excitable model: k, a, eps0, mu1, mu2 (illustrative values).
K, A, EPS0, MU1, MU2 = 8.0, 0.15, 0.002, 0.2, 0.3
#: Activation threshold on the normalised variable u.
U_ACT = 0.85
#: The meshes (mm), coarse to fine; the last is the reference.
MESHES = {"0.5 mm": 0.5, "0.25 mm": 0.25, "0.125 mm": 0.125}
#: Nominal diffusion along and across the fibres (mm^2 per time unit; illustrative).
D_FIBRE, D_CROSS = 0.4, 0.1
#: Samples of the activation profile along the fibres, on the mid-line (mm).
PROFILE = [2.0 * i for i in range(1, 10)]
#: Thresholds of the study (the user's): absolute (time units/mm) and relative.
MAX_ABS, MAX_REL = Fraction(1, 10), Fraction(5, 100)
SEED = 2022


def cohort() -> list[tuple[str, float, float]]:
    """The cases: name, diffusion along and across the fibres."""
    rng = random.Random(SEED)
    cases = [("case 1", D_FIBRE, D_CROSS)]
    for i in range(2, 9):
        scale, ratio = rng.uniform(0.7, 1.3), rng.uniform(3.0, 6.0)
        if i == 6:  # slow conduction, as in a border zone
            scale = 0.3
        cases.append((f"case {i}" + (" (border zone)" if i == 6 else ""),
                      D_FIBRE * scale, D_FIBRE * scale / ratio))
    return cases


def simulate(dx: float, d_x: float, d_y: float) -> tuple[float, list[float]]:
    """Activation time of the far corner per mm of distance, and the activation profile."""
    nx, ny = int(round(LX / dx)) + 1, int(round(LY / dx)) + 1
    u, w = np.zeros((nx, ny)), np.zeros((nx, ny))
    x = np.arange(nx)[:, None] * dx
    y = np.arange(ny)[None, :] * dx
    stim_region = (x <= STIM + 1e-9) & (y <= STIM + 1e-9)
    act = np.full((nx, ny), np.nan)
    t = 0.0
    while t < T_END and np.isnan(act).any():
        p = np.pad(u, 1, mode="reflect")
        lap = (d_x * (p[2:, 1:-1] - 2 * u + p[:-2, 1:-1])
               + d_y * (p[1:-1, 2:] - 2 * u + p[1:-1, :-2])) / dx ** 2
        stim = np.where(stim_region & (t < 1.0), 0.5, 0.0)
        eps = EPS0 + MU1 * w / (u + MU2)
        nu = u + DT * (lap - K * u * (u - A) * (u - 1) - u * w + stim)
        w = w + DT * eps * (-w - K * u * (u - A - 1))
        up = (u < U_ACT) & (nu >= U_ACT) & np.isnan(act)
        act[up] = t + DT * (U_ACT - u[up]) / (nu[up] - u[up])
        u, t = nu, t + DT
    if np.isnan(act).any():
        raise RuntimeError(f"not all activated by {T_END} (dx {dx})")
    mid = int(round(LY / 2 / dx))
    corner = float(act[-1, -1]) / math.hypot(LX, LY)
    return corner, [float(act[int(round(px / dx)), mid]) for px in PROFILE]


def dec(v: float) -> Fraction:
    """A value written with 4 decimals, as a fraction."""
    return Fraction(round(v * 10000), 10000)


def main() -> int:
    cases = cohort()
    names = [c[0] for c in cases]
    runs = [[simulate(dx, dfx, dfy) for dx in MESHES.values()] for _, dfx, dfy in cases]
    corner = [[dec(r[0]) for r in case] for case in runs]
    profile = [[[dec(v) for v in r[1]] for r in case] for case in runs]
    for name, ea, er in zip(names, cohort_errors(corner), cohort_errors(profile, True)):
        print(f"  {name}: corner error {[round(e, 4) for e in ea]}, "
              f"profile error {[round(e, 4) for e in er]}")
    meshes = list(MESHES)

    def corner_cert(mesh: str) -> dict:
        return cohort_convergence_certificate(
            meshes=meshes, mesh=mesh, results=corner, names=names, max_error=MAX_ABS,
            quantity="activation time of the far corner per mm",
            units="time units/mm")

    good = {"cohort_convergence_corner": corner_cert("0.25 mm"),
            "cohort_convergence_profile": cohort_convergence_certificate(
                meshes=meshes, mesh="0.25 mm", results=profile, names=names,
                max_error=MAX_REL, relative=True,
                quantity="activation profile along the fibres")}
    bad = {"cohort_convergence_coarse": corner_cert("0.5 mm")}
    results = check(list(good.values()) + list(bad.values()))
    for name, r in zip(list(good) + list(bad), results):
        print(f"  {name}: {'OK' if r.ok else 'refused'}: {r.summary[:300]}")
    ok = all(r.ok for r in results[:len(good)]) and not any(r.ok for r in results[len(good):])
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in good.items():
            (out / f"valid_{name}.json").write_text(json.dumps(c) + "\n")
        for name, c in bad.items():
            (out / f"invalid_{name}.json").write_text(json.dumps(c) + "\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
