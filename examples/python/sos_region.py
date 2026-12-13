#!/usr/bin/env python3
"""Where is a nonlinear system stable? Regions of attraction, and systems that move in steps.

A **softening** spring (``ẍ = −x − ẋ + x³``) pushes outwards far from rest: it is not stable
from every state, so ``sos_lyapunov_certificate`` refuses it. It is stable near rest, and
``sos_region_certificate`` finds a **region** ``V(x) < c`` from which every motion returns:
``V = xᵀPx`` from the linearisation, the level ``c`` and a multiplier ``s(x) ≥ 0`` with
``−∇V·f − 2αV − s·(c − V)`` a sum of squares (``sos-region``). Lean proves
``x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε`` for every motion that starts in the region, and claims
nothing outside it.

In discrete time (``dt-sos-lyapunov``), ``x[k+1] = f(x[k])`` with ``f`` polynomial:
* the same first-order system ``ẋ = −x + x³`` sampled by the Euler rule with step ``STEP``:
  ``x[k+1] = (1 − STEP) x[k] + STEP x[k]³``, stable only near rest (a region);
* a **cascade** ``x₀[k+1] = x₀[k]/2``, ``x₁[k+1] = x₁[k]/2 + x₀[k]²``, stable from every
  state: a quartic ``V`` (global).

Usage:
    python3 sos_region.py            # build, check, print a summary
    python3 sos_region.py --write    # also refresh examples/certificates/

Question: Where is a nonlinear system stable (a softening spring near rest), and is a system
    that moves in steps with polynomial updates stable?
Topic: Control
"""

from __future__ import annotations

import copy
import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, dt_sos_lyapunov_certificate,
                         sos_lyapunov_certificate, sos_region_certificate)

SPRING = F(1)         # linear stiffness per unit mass (1/s²)
DAMPING = F(1)        # damping per unit mass (1/s)
SOFTENING = F(1)      # cubic softening per unit mass (1/(m²·s²))
STEP = F(1, 2)        # Euler step of the sampled first-order system (s)
SIM_STEP = 1e-3       # Runge-Kutta step of the check simulation (s)
SIM_TIME = 20.0       # simulated time (s)
TAMPER_LEVEL = 4      # a tampered certificate claims this many times the level


def frac(r: dict) -> F:
    return F(r["num"], r["den"])


def rat(x: F) -> dict:
    return {"num": x.numerator, "den": x.denominator}


def ev(poly: list[dict], x) -> float:
    return sum(float(frac(t["c"])) * math.prod(xi ** k for xi, k in zip(x, t["e"]))
               for t in poly)


def simulate(f: list[list[dict]], x0) -> list[float]:
    """Float Runge-Kutta of ``ẋ = f(x)`` from ``x0`` for ``SIM_TIME``; the final state (or
    the state when it leaves a large ball)."""
    x, t = list(x0), 0.0
    rhs = lambda y: [ev(p, y) for p in f]
    while t < SIM_TIME and max(abs(v) for v in x) < 1e3:
        k1 = rhs(x)
        k2 = rhs([xi + SIM_STEP / 2 * k for xi, k in zip(x, k1)])
        k3 = rhs([xi + SIM_STEP / 2 * k for xi, k in zip(x, k2)])
        k4 = rhs([xi + SIM_STEP * k for xi, k in zip(x, k3)])
        x = [xi + SIM_STEP / 6 * (p + 2 * q + 2 * r + s)
             for xi, p, q, r, s in zip(x, k1, k2, k3, k4)]
        t += SIM_STEP
    return x


def main() -> int:
    spring = [{(0, 1): 1}, {(1, 0): -SPRING, (0, 1): -DAMPING, (3, 0): SOFTENING}]
    try:
        sos_lyapunov_certificate(spring, degree=4)
        print("softening spring, every state: certified (UNEXPECTED)")
        return 1
    except ValueError:
        print("softening spring, every state: refused (far from rest it pushes outwards)")
    good = {}
    c = good["softening_spring_region"] = sos_region_certificate(spring)
    level = frac(c["level"])
    p00 = sum(frac(t["c"]) for t in c["V"] if t["e"] == [2, 0])
    reach = math.sqrt(level / p00)  # largest start at rest inside the region
    print(f"softening spring, region V(x) < {float(level):.3f}: certified, alpha = "
          f"{float(frac(c['alpha'])):.4f}; from rest, every start |x| < {reach:.3f} m returns")
    inside = simulate(c["f"], (0.99 * reach, 0.0))
    outside = simulate(c["f"], (2.0, 0.0))
    print(f"  simulated from {0.99 * reach:.3f} m: ends at {max(map(abs, inside)):.2e}; "
          f"from 2 m (outside): ends at {max(map(abs, outside)):.2e} (not covered)")
    if max(map(abs, inside)) > 1e-2:
        print("UNEXPECTED: a start inside the region did not return")
        return 1
    sampled = [{(1,): 1 - STEP, (3,): STEP}]
    d = good["sampled_cubic_region"] = dt_sos_lyapunov_certificate(sampled, region=True)
    lv = frac(d["level"]) / sum(frac(t["c"]) for t in d["V"])
    print(f"sampled ẋ = −x + x³ (step {STEP} s), region x² ≤ {float(lv):.3f}: certified, "
          f"rho = {float(frac(d['rho'])):.4f} per step")
    cascade = [{(1, 0): F(1, 2)}, {(0, 1): F(1, 2), (2, 0): 1}]
    good["cascade_global"] = dt_sos_lyapunov_certificate(cascade, degree=4)
    print(f"cascade, every state (quartic V): certified, rho = "
          f"{float(frac(good['cascade_global']['rho'])):.4f} per step")
    bad = {}
    b = copy.deepcopy(good["softening_spring_region"])
    b["level"] = rat(TAMPER_LEVEL * level)
    bad["spring_region_too_large"] = b
    b = copy.deepcopy(good["cascade_global"])
    b["rho"] = rat(frac(b["rho"]) / 2)
    bad["cascade_faster"] = b
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(tampered) {k}" for k in bad]
    ok_all = True
    print()
    for name, res in zip(names, results):
        expected = not name.startswith("(tampered)")
        print(f"{name:36s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in good.items():
            (out / f"valid_sos_{name}.json").write_text(json.dumps(c) + "\n")
        for name, c in bad.items():
            (out / f"invalid_sos_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
