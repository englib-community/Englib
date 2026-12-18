#!/usr/bin/env python3
"""Code verification of a bidomain-with-bath solver on the FDA test problem in 1D.

A small vertex-centred finite-volume solver (explicit Euler for the voltage and the cell model,
a tridiagonal solve for the extracellular potential at every step, the ground electrode at
x = -1) solves the FDA problem of Section 3.3.1 (FDA/CDRH, *Verification Test Problems Cardiac
Electrophysiology Modeling Software*, 2023): tissue on [0, 1] between two bath slabs, up to
t = 1, on four grids. The checker computes the exact voltage and extracellular potential itself
and finds second-order convergence of both, with the ground electrode and, shifted by a
constant, without it. A copy of the solver that gives the control volumes at the ends of the
tissue a full cell instead of a half one, a classic mistake, is caught.

Usage:
    python3 cardiac_bath_verification.py            # build, check, print a summary
    python3 cardiac_bath_verification.py --write    # also refresh examples/certificates/

Question: Does a bidomain solver with a bath converge to the exact solution at its formal order?
Topic: Biotechnology and health
"""

from __future__ import annotations

import json
import math
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, cardiac_bath_certificate, check, fda_bath_exact

#: FDA 2023, Section 3.3.1: surface-to-volume ratio, capacitance, k = 1/sqrt(2), stimulus.
CHI, CM, KAPPA, ALPHA = 3.0, 2.0, 1 / math.sqrt(2), 0.01
#: Conductivities: intracellular, extracellular (1 - k) s_i / k, bath s_e / 2.
SIGMA_I = 1.1 / math.pi ** 2
SIGMA_E = (1 - KAPPA) * SIGMA_I / KAPPA
SIGMA_B = SIGMA_E / 2
BETA = -1.1 * (1 - KAPPA)
T_END = 1.0
GRIDS = (4, 8, 16, 32)


def tridiag(lo: list[float], di: list[float], up: list[float], rhs: list[float]) -> list[float]:
    """Thomas algorithm."""
    n = len(di)
    c, d = [0.0] * n, [0.0] * n
    c[0], d[0] = up[0] / di[0], rhs[0] / di[0]
    for i in range(1, n):
        m = di[i] - lo[i] * c[i - 1]
        c[i] = up[i] / m if i < n - 1 else 0.0
        d[i] = (rhs[i] - lo[i] * d[i - 1]) / m
    x = [0.0] * n
    x[-1] = d[-1]
    for i in range(n - 2, -1, -1):
        x[i] = d[i] - c[i] * x[i + 1]
    return x


def solve(n: int, half_cells: bool = True) -> tuple[list[float], list[float], list[float]]:
    """Nodes x_i = -1 + i h on [-1, 2] (h = 1 / n), phi_e at every node and V at the tissue
    nodes at t = 1, with dt = h^2 / 2. The control volumes at the ends of the tissue are half
    cells, or, with ``half_cells=False``, full ones (the mistake)."""
    h = 1 / n
    N = 3 * n
    xs = [-1 + i * h for i in range(N + 1)]
    t0, t1 = n, 2 * n                        # the tissue nodes x = 0 and x = 1
    tissue = range(t0, t1 + 1)
    steps = 2 * n * n
    dt = T_END / steps
    v = {i: math.cos(math.pi * xs[i]) - ALPHA * xs[i] / SIGMA_E for i in tissue}
    u1 = {i: 1 + xs[i] + math.cos(math.pi * xs[i]) for i in tissue}
    u2 = {i: (1 + xs[i]) ** -0.5 for i in tissue}
    u3 = {i: -ALPHA * xs[i] / SIGMA_E for i in tissue}

    def in_tissue(i: int) -> bool:          # the face between nodes i and i + 1
        return t0 <= i and i + 1 <= t1

    sig = [SIGMA_I + SIGMA_E if in_tissue(i) else SIGMA_B for i in range(N)]

    def potential() -> list[float]:
        lo, di, up, rhs = [0.0] * (N + 1), [0.0] * (N + 1), [0.0] * (N + 1), [0.0] * (N + 1)
        di[0] = 1.0                          # ground electrode: phi_e(-1) = 0
        for i in range(1, N + 1):
            for j, f in ((i - 1, i - 1), (i + 1, i)):
                if 0 <= j <= N:
                    di[i] -= sig[f] / h
                    if j < i:
                        lo[i] += sig[f] / h
                    else:
                        up[i] += sig[f] / h
                    if in_tissue(f):
                        rhs[i] -= SIGMA_I * (v[j] - v[i]) / h
            if i == N:
                rhs[i] -= ALPHA              # the stimulus current entering at x = 2
        return tridiag(lo, di, up, rhs)

    phi = potential()
    for _ in range(steps):
        nv = {}
        for i in tissue:
            flux = sum(SIGMA_I * ((v[j] + phi[j]) - (v[i] + phi[i])) / h
                       for j, f in ((i - 1, i - 1), (i + 1, i)) if 0 <= f < N and in_tissue(f))
            vol = h / 2 if half_cells and i in (t0, t1) else h
            w = u1[i] + u3[i] - v[i]
            iion = -(CM / 2) * w * u2[i] ** 2 * (v[i] - u3[i]) + BETA * (v[i] - u3[i]) / CHI
            nv[i] = v[i] + dt * (flux / vol / CHI - iion) / CM
            du1 = w * w * u2[i] ** 2 + 0.5 * w * u2[i] ** 2 * (v[i] - u3[i])
            du2 = -w * u2[i] ** 3
            u1[i], u2[i] = u1[i] + dt * du1, u2[i] + dt * du2
        v = nv
        phi = potential()
    return xs, phi, [v[i] for i in tissue]


def errors(xs, phi, vs):
    """Largest nodal errors of V and phi_e (floating point, for the summary)."""
    ev = max(abs(a - fda_bath_exact(T_END, x)[0]) for x, a in
             zip([x for x in xs if 0 <= x <= 1], vs))
    ep = max(abs(a - fda_bath_exact(T_END, x)[1]) for x, a in zip(xs, phi))
    return ev, ep


def certificate(half_cells: bool = True, shift: float = 0.0) -> dict:
    levels = []
    for n in GRIDS:
        xs, phi, vs = solve(n, half_cells)
        levels.append((1 / n, [xs], [p + shift for p in phi], vs))
    return cardiac_bath_certificate(
        problem="bath-1d", ground=shift == 0.0, time=1, levels=levels, formal_order=2,
        tolerance="1/5", solver="finite volume, explicit Euler" +
        ("" if half_cells else " (full cells at the ends of the tissue)"))


def main() -> int:
    for n in GRIDS:
        ev, ep = errors(*solve(n))
        print(f"  n = {n:3d}: largest error of V {ev:.2e}, of phi_e {ep:.2e}")
    good = {"cardiac_bath_convergence": certificate(),
            "cardiac_bath_convergence_shifted": certificate(shift=0.37)}
    bad = {"cardiac_bath_convergence_cells": certificate(half_cells=False)}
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
