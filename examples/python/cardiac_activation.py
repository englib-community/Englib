#!/usr/bin/env python3
"""Activation times, action potential durations and conduction velocity from simulated traces.

A 1D cable of excitable tissue (20 mm, two-variable cell model of the Aliev-Panfilov type,
explicit finite differences, zero flux at both ends) is stimulated at its left end, and the
voltage is recorded at 5, 10 and 15 mm. The certificate gives the traces and the quantities of
interest computed from them: the activation time (when the voltage first passes 0 mV, as in the
N-version benchmark of Niederer et al. 2011), APD90 and the conduction velocities. The checker
recomputes each from the samples. A copy that states the velocities with the distance in cm
instead of mm, a classic slip, is refused.

The cell model, its parameters, the voltage scale (-85 to 15 mV) and the time unit are
illustrative: this is about checking quantities read off traces, not about a heart.

Usage:
    python3 cardiac_activation.py            # simulate, check, print a summary
    python3 cardiac_activation.py --write    # also refresh examples/certificates/

Question: Are the activation times, APD and conduction velocity read off my traces right?
Topic: Biotechnology and health
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, action_potential_duration, activation_time,
                         activation_times_certificate, check)

#: Cable length and step (mm), time step and end (model time units), diffusion (mm^2 per unit).
LENGTH, DX, DT, T_END, DIFFUSION = 20.0, 0.1, 0.01, 60.0, 0.1
#: Two-variable excitable model: k, a, eps0, mu1, mu2 (illustrative values).
K, A, EPS0, MU1, MU2 = 8.0, 0.15, 0.002, 0.2, 0.3
RECORD = {"P1": 5.0, "P2": 10.0, "P3": 15.0}
#: Every 25th step is recorded.
EVERY = 25


def simulate() -> dict[str, tuple[list[float], list[float]]]:
    """The traces (t, V in mV) at the recording points."""
    n = int(round(LENGTH / DX)) + 1
    u, w = [0.0] * n, [0.0] * n
    at = {name: int(round(x / DX)) for name, x in RECORD.items()}
    traces = {name: ([], []) for name in RECORD}
    for step in range(int(round(T_END / DT)) + 1):
        t = step * DT
        if step % EVERY == 0:
            for name, i in at.items():
                traces[name][0].append(round(t, 6))
                traces[name][1].append(-85 + 100 * u[i])
        lap = [((u[i - 1] if i > 0 else u[1]) - 2 * u[i] + (u[i + 1] if i < n - 1 else u[n - 2]))
               / DX ** 2 for i in range(n)]
        nu, nw = [0.0] * n, [0.0] * n
        for i in range(n):
            stim = 0.5 if t < 1.0 and i * DX < 1.0 else 0.0
            eps = EPS0 + MU1 * w[i] / (u[i] + MU2)
            nu[i] = u[i] + DT * (DIFFUSION * lap[i] - K * u[i] * (u[i] - A) * (u[i] - 1)
                                 - u[i] * w[i] + stim)
            nw[i] = w[i] + DT * eps * (-w[i] - K * u[i] * (u[i] - A - 1))
        u, w = nu, nw
    return traces


def certificate(traces, distance_scale: float = 1.0) -> dict:
    acts = {name: activation_time(t, v, 0) for name, (t, v) in traces.items()}
    rows = [{"name": name, "position": [RECORD[name]], "t": t, "V": v, "activation": acts[name],
             "apd": (0.9, action_potential_duration(t, v, 0.9, 0))}
            for name, (t, v) in traces.items()]
    vels = [{"from": "P1", "to": b, "tolerance": 1e-6,
             "value": distance_scale * (RECORD[b] - RECORD["P1"]) / (acts[b] - acts["P1"])}
            for b in ("P2", "P3")]
    return activation_times_certificate(
        traces=rows, threshold=0, tolerance=1e-6, velocities=vels,
        source="1D cable, two-variable excitable model (illustrative)")


def main() -> int:
    traces = simulate()
    good = {"activation_times_cable": certificate(traces)}
    bad = {"activation_times_cable_cm": certificate(traces, distance_scale=0.1)}
    for name, (t, v) in traces.items():
        print(f"  {name}: activation {activation_time(t, v, 0):.3f}, "
              f"APD90 {action_potential_duration(t, v, 0.9, 0):.3f}")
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
