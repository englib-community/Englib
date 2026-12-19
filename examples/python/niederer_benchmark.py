#!/usr/bin/env python3
"""The N-version cardiac benchmark of Niederer et al. (2011): set-up and convergence at P8.

The benchmark (Phil. Trans. R. Soc. A 369 (2011) 4331-4351, Tables 1-3): monodomain equations
on a 20 x 7 x 3 mm slab, fibres along the long side, stimulated in a 1.5 mm cube at one corner;
the activation time (0 mV) at P8, the opposite corner, for space steps 0.5, 0.2, 0.1 mm and time
steps 0.05, 0.01, 0.005 ms. The certificate states the set-up the code used and its runs; the
checker compares the set-up with Table 3 (computing the monodomain conductivities itself) and
checks the grid convergence index of the activation time at P8 against the claimed uncertainty.

This example runs the benchmark's slab, stimulus, chi, C_m and conductivities with explicit
finite differences, but with a two-variable cell model of the Aliev-Panfilov type
(illustrative parameters) instead of the ten Tusscher and Panfilov (2006) model: its activation
times are NOT those of the benchmark, and the certificate says which cell model was used. The
run at 0.1 mm and 0.05 ms is left out: the explicit scheme is unstable there (several codes of
the paper failed at that combination too).

The simulations take several minutes; their results are stored below (RESULTS) and rebuilt with
``--simulate``. Two copies are refused: one with the intracellular conductivities instead of the
monodomain ones, and one claiming an uncertainty smaller than the grid convergence index.

Usage:
    python3 niederer_benchmark.py              # check the stored results
    python3 niederer_benchmark.py --simulate   # rerun the simulations (minutes) and print them
    python3 niederer_benchmark.py --write      # also refresh examples/certificates/

Question: Does my cardiac code run the N-version benchmark as defined, and is it converged?
Topic: Biotechnology and health
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, NIEDERER_2011_SETUP, check, niederer_benchmark_certificate

#: Two-variable excitable model: k, a, eps0, mu1, mu2, and its time scale (ms; illustrative).
K, A, EPS0, MU1, MU2, TIME_SCALE = 8.0, 0.15, 0.002, 0.2, 0.3, 5.0
#: Voltage scale: V = V_REST + V_SPAN u (mV); activation at V = 0 mV.
V_REST, V_SPAN = -85.0, 100.0
#: Longest simulated time (ms).
T_END = 400.0
#: The runs: (dx mm, dt ms); 0.1 mm with 0.05 ms is unstable for the explicit scheme.
RUNS = [(dx, dt) for dx in ("0.5", "0.2", "0.1") for dt in ("0.05", "0.01", "0.005")
        if not (dx == "0.1" and dt == "0.05")]
#: Activation times at P8 (ms) from ``--simulate``, three decimals, keyed by (dx, dt).
RESULTS: dict[tuple[str, str], str] = {
    ("0.5", "0.05"): "149.502", ("0.5", "0.01"): "148.848", ("0.5", "0.005"): "148.761",
    ("0.2", "0.05"): "140.074", ("0.2", "0.01"): "139.533", ("0.2", "0.005"): "139.457",
    ("0.1", "0.01"): "137.362", ("0.1", "0.005"): "137.287",
}
#: Claimed uncertainty (ms) of the activation time at P8 on the 0.1 mm mesh.
UNCERTAINTY = Fraction(5, 2)
#: Formal order in space of the finite differences.
FORMAL_ORDER = 2
CELL_MODEL = "two-variable Aliev-Panfilov type (illustrative), not ten Tusscher-Panfilov 2006"


def activation_at_p8(dx: float, dt: float) -> float:
    """Activation time (ms) at P8 for the benchmark slab, explicit finite differences."""
    import numpy as np
    st = NIEDERER_2011_SETUP
    lx, ly, lz = (float(v) for v in st["dimensions"])
    chi_cm = float(st["chi"] * st["capacitance"])           # uF/mm^3
    d_long = float(st["sigmaLong"]) / chi_cm                 # S/m = mS/mm, so mm^2/ms
    d_trans = float(st["sigmaTrans"]) / chi_cm
    stim = float(st["stimulusAmplitude"]) / 1000 / chi_cm / V_SPAN  # uA/cm^3 -> uA/mm^3 -> u/ms
    edge, dur = float(st["stimulusEdge"]), float(st["stimulusDuration"])
    n = [int(round(L / dx)) + 1 for L in (lx, ly, lz)]
    x, y, z = (np.arange(m) * dx for m in n)
    cube = ((x[:, None, None] <= edge + 1e-9) & (y[None, :, None] <= edge + 1e-9)
            & (z[None, None, :] <= edge + 1e-9))
    u, w = np.zeros(n), np.zeros(n)
    u_act = (0.0 - V_REST) / V_SPAN
    t = 0.0
    while t < T_END:
        p = np.pad(u, 1, mode="reflect")  # zero flux: mirrored neighbours
        lap = (d_long * (p[2:, 1:-1, 1:-1] + p[:-2, 1:-1, 1:-1])
               + d_trans * (p[1:-1, 2:, 1:-1] + p[1:-1, :-2, 1:-1]
                            + p[1:-1, 1:-1, 2:] + p[1:-1, 1:-1, :-2])
               - 2 * (d_long + 2 * d_trans) * u) / dx ** 2
        eps = EPS0 + MU1 * w / (u + MU2)
        du = lap + (-K * u * (u - A) * (u - 1) - u * w) / TIME_SCALE
        if t < dur:
            du = du + np.where(cube, stim, 0.0)
        nu = u + dt * du
        w = w + dt * eps * (-w - K * u * (u - A - 1)) / TIME_SCALE
        if nu[-1, -1, -1] >= u_act:
            return t + dt * (u_act - u[-1, -1, -1]) / (nu[-1, -1, -1] - u[-1, -1, -1])
        u, t = nu, t + dt
    raise RuntimeError(f"P8 not activated by {T_END} ms (dx {dx}, dt {dt})")


def runs_of(results) -> list:
    return [(Fraction(dx), Fraction(dt), Fraction(v)) for (dx, dt), v in results.items()]


def main() -> int:
    results = RESULTS
    if "--simulate" in sys.argv:
        results = {}
        for dx, dt in RUNS:
            results[(dx, dt)] = f"{activation_at_p8(float(dx), float(dt)):.3f}"
            print(f"    ({dx!r}, {dt!r}): {results[(dx, dt)]!r},", flush=True)
    runs = runs_of(results)
    good = {"niederer_benchmark": niederer_benchmark_certificate(
        runs=runs, uncertainty=UNCERTAINTY, formal_order=FORMAL_ORDER, cell_model=CELL_MODEL,
        code="englib example (explicit finite differences)")}
    bidomain = dict(NIEDERER_2011_SETUP, sigmaLong=Fraction(17, 100), sigmaTrans=Fraction(19, 1000))
    bad = {
        "niederer_benchmark_intracellular": niederer_benchmark_certificate(
            runs=runs, uncertainty=UNCERTAINTY, formal_order=FORMAL_ORDER, setup=bidomain,
            cell_model=CELL_MODEL),
        "niederer_benchmark_overclaimed": niederer_benchmark_certificate(
            runs=runs, uncertainty=UNCERTAINTY / 4, formal_order=FORMAL_ORDER,
            cell_model=CELL_MODEL)}
    results_ = check(list(good.values()) + list(bad.values()))
    for name, r in zip(list(good) + list(bad), results_):
        print(f"  {name}: {'OK' if r.ok else 'refused'}: {r.summary[:240]}")
    ok = all(r.ok for r in results_[:len(good)]) and not any(r.ok for r in results_[len(good):])
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in good.items():
            (out / f"valid_{name}.json").write_text(json.dumps(c) + "\n")
        for name, c in bad.items():
            (out / f"invalid_{name}.json").write_text(json.dumps(c) + "\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
