#!/usr/bin/env python3
"""Validation of an activation map: RMS error and correlation at the sites of a recording.

A sheet of excitable tissue (20 x 7 mm, two-variable cell model of the Aliev-Panfilov type,
fibres along the long side, explicit finite differences, zero flux on the edges) is stimulated
in a 1.5 mm corner square, as the slab of the N-version benchmark of Niederer et al. (2011) seen
from above. Its activation times at 18 sites are compared with a "measured" map, as optical
mapping data are compared with simulations in Pathmanathan and Gray (2018), Figure 4: by the
root mean squared error and Pearson's correlation coefficient.

The measurements here are SYNTHETIC: a run of the same model on a grid twice as fine, plus a
seeded noise of up to 0.3 time units standing in for the error of the mapping system. No heart
was measured; the point is the check, not the model. A second certificate comes from a run with
the fibres turned by 90 degrees, a classic set-up error: the activation pattern changes, and
the checker refuses it.

The cell model, its parameters, the diffusion coefficients and the time unit are illustrative.
The thresholds (RMS at most 2.5 time units, r at least 0.95) are the user's choice. The
model, on a grid of 0.25 mm, is slower than the finer run (Niederer et al. 2011 also saw the
waves speed up as grids were refined): the report gives that bias.

Usage:
    python3 cardiac_map_validation.py            # simulate, check, print a summary
    python3 cardiac_map_validation.py --write    # also refresh examples/certificates/

Question: Does my simulated activation map agree with the measured one?
Topic: Biotechnology and health
"""

from __future__ import annotations

import json
import random
import sys
from fractions import Fraction

import numpy as np

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, paired_comparison,
                         paired_comparison_certificate)

#: Sheet size (mm), stimulated corner square (mm), time step and end (model time units).
LX, LY, STIM, DT, T_END = 20.0, 7.0, 1.5, 0.02, 160.0
#: Diffusion along and across the fibres (mm^2 per time unit; illustrative, ratio 4).
D_FIBRE, D_CROSS = 0.1, 0.025
#: Two-variable excitable model: k, a, eps0, mu1, mu2 (illustrative values).
K, A, EPS0, MU1, MU2 = 8.0, 0.15, 0.002, 0.2, 0.3
#: Activation threshold on the normalised variable u (0 mV on the -85 to 15 mV scale).
U_ACT = 0.85
#: Recording sites: a 6 x 3 grid (mm).
SITES = {f"E{i}{j}": (2.0 + 3.2 * i, 1.0 + 2.5 * j) for i in range(6) for j in range(3)}
#: Thresholds of the comparison (the user's requirement, time units and dimensionless).
MAX_RMS, MIN_R = Fraction(5, 2), Fraction(95, 100)
#: Synthetic measurement noise: half-width (time units) and seed.
NOISE, SEED = 0.3, 2011


def activation_map(dx: float, d_x: float, d_y: float) -> dict[str, float]:
    """Activation times (first time u passes U_ACT, interpolated) at the sites."""
    nx, ny = int(round(LX / dx)) + 1, int(round(LY / dx)) + 1
    u, w = np.zeros((nx, ny)), np.zeros((nx, ny))
    x = np.arange(nx)[:, None] * dx
    y = np.arange(ny)[None, :] * dx
    stim_region = (x < STIM) & (y < STIM)
    act = np.full((nx, ny), np.nan)
    for step in range(int(round(T_END / DT))):
        t = step * DT
        p = np.pad(u, 1, mode="reflect")  # zero flux: mirror the neighbours
        lap_x = (p[2:, 1:-1] - 2 * u + p[:-2, 1:-1]) / dx ** 2
        lap_y = (p[1:-1, 2:] - 2 * u + p[1:-1, :-2]) / dx ** 2
        stim = np.where(stim_region & (t < 1.0), 0.5, 0.0)
        eps = EPS0 + MU1 * w / (u + MU2)
        nu = u + DT * (d_x * lap_x + d_y * lap_y - K * u * (u - A) * (u - 1) - u * w + stim)
        w = w + DT * eps * (-w - K * u * (u - A - 1))
        up = (u < U_ACT) & (nu >= U_ACT) & np.isnan(act)
        act[up] = t + DT * (U_ACT - u[up]) / (nu[up] - u[up])
        u = nu
    return {name: float(act[int(round(sx / dx)), int(round(sy / dx))])
            for name, (sx, sy) in SITES.items()}


def dec(v: float) -> Fraction:
    """A value written with 3 decimals, as a fraction."""
    return Fraction(round(v * 1000), 1000)


def certificate(model: dict[str, float], measured: dict[str, float], label: str) -> dict:
    names = list(SITES)
    return paired_comparison_certificate(
        simulated=[dec(model[n]) for n in names], measured=[dec(measured[n]) for n in names],
        sites=names, max_rms=MAX_RMS, min_correlation=MIN_R,
        quantity=f"activation time ({label}; synthetic measurements)", units="time units")


def main() -> int:
    rng = random.Random(SEED)
    fine = activation_map(0.125, D_FIBRE, D_CROSS)
    measured = {n: v + rng.uniform(-NOISE, NOISE) for n, v in fine.items()}
    model = activation_map(0.25, D_FIBRE, D_CROSS)
    turned = activation_map(0.25, D_CROSS, D_FIBRE)
    names = list(SITES)
    for label, m in (("model", model), ("fibres turned", turned)):
        q = paired_comparison([m[n] for n in names], [measured[n] for n in names])
        print(f"  {label}: RMS {q['rms']:.3f}, r {q['pearson']:.4f}, bias {q['bias']:.3f}")
    good = {"paired_comparison_activation_map": certificate(model, measured, "model")}
    bad = {"paired_comparison_fibres_turned": certificate(turned, measured, "fibres turned")}
    results = check(list(good.values()) + list(bad.values()))
    for name, r in zip(list(good) + list(bad), results):
        print(f"  {name}: {'OK' if r.ok else 'refused'}: {r.summary[:200]}")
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
