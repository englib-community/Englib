#!/usr/bin/env python3
"""Certify a nonlinear system with a polynomial Lyapunov function (sums of squares).

Many devices are not linear: a spring that hardens when stretched, a damper whose force grows
with the cube of the speed. For a system ``ẋ = f(x)`` whose right-hand side is a polynomial, a
quadratic ``V(x) = xᵀPx`` is often not enough to prove stability, but a polynomial ``V`` of
higher degree is. ``sos_lyapunov_certificate`` (untrusted Python, exact fractions) looks for
``V`` with ``V(x) ≥ ε|x|²`` and ``−∇V·f − 2αV`` a **sum of squares**, written as Gram forms
``z(x)ᵀ Q z(x)`` with ``Q = L·diag(D)·Lᵀ``, ``D ≥ 0``. Lean checks both identities coefficient by
coefficient (``sos-lyapunov``) and proves ``x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε`` for every motion.

Systems (states and time in consistent units; unit mass):
* ``cubic_damping``: ``ẋ = −x − x³``, a first-order system with an extra cubic damping.
* ``hardening_spring``: ``ẍ = −SPRING x − DAMPING ẋ − HARDENING x³`` (a Duffing oscillator).
  No quadratic ``V`` works for every state (degree 2 is refused); a quartic one does, close to
  the energy ``ẋ²/2 + SPRING x²/2 + HARDENING x⁴/4``.
* A **softening** spring (``+ x³``) is refused: indeed far from rest it pushes outwards, and
  the claim "every state returns" is false.

Usage:
    python3 sos_lyapunov.py            # build, check, print a summary
    python3 sos_lyapunov.py --write    # also refresh examples/certificates/

Question: Is a nonlinear system (polynomial forces, a hardening spring) stable, and how far can
    its states go?
Topic: Control
"""

from __future__ import annotations

import copy
import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, sos_lyapunov_certificate

SPRING = F(1)          # linear stiffness per unit mass (1/s²)
DAMPING = F(1)         # damping per unit mass (1/s)
HARDENING = F(1)       # cubic stiffness per unit mass (1/(m²·s²))
DEGREE = 4             # degree of the polynomial Lyapunov function
SIM_START = (2.0, 0.0)  # simulated start: 2 m, at rest
SIM_STEP = 1e-3        # Runge-Kutta step (s)
SIM_TIME = 10.0        # simulated time (s)


def rat(x: F) -> dict:
    return {"num": x.numerator, "den": x.denominator}


def frac(r: dict) -> F:
    return F(r["num"], r["den"])


def oscillator(cubic: F) -> list[dict]:
    """``ẋ₀ = x₁``, ``ẋ₁ = −SPRING x₀ − DAMPING x₁ + cubic x₀³``."""
    return [{(0, 1): 1}, {(1, 0): -SPRING, (0, 1): -DAMPING, (3, 0): cubic}]


def ev(poly: list[dict], x) -> float:
    return sum(float(frac(t["c"])) * math.prod(xi ** k for xi, k in zip(x, t["e"]))
               for t in poly)


def simulate(cert: dict) -> float:
    """Float Runge-Kutta of the certified system from ``SIM_START``; returns the largest ratio
    ``x(t)ᵢ² / (e^{−2αt} V(x(0)) / ε)`` seen (at most 1 by the theorem)."""
    f = cert["f"]
    a, eps = float(frac(cert["alpha"])), float(frac(cert["epsilon"]))
    x, t, worst = list(SIM_START), 0.0, 0.0
    v0 = ev(cert["V"], x)
    rhs = lambda y: [ev(p, y) for p in f]
    while t < SIM_TIME:
        k1 = rhs(x)
        k2 = rhs([xi + SIM_STEP / 2 * k for xi, k in zip(x, k1)])
        k3 = rhs([xi + SIM_STEP / 2 * k for xi, k in zip(x, k2)])
        k4 = rhs([xi + SIM_STEP * k for xi, k in zip(x, k3)])
        x = [xi + SIM_STEP / 6 * (p + 2 * q + 2 * r + s)
             for xi, p, q, r, s in zip(x, k1, k2, k3, k4)]
        t += SIM_STEP
        bound = math.exp(-2 * a * t) * v0 / eps
        worst = max(worst, max(xi * xi for xi in x) / bound)
    return worst


def main() -> int:
    good = {}
    good["cubic_damping"] = sos_lyapunov_certificate([{(1,): -1, (3,): -1}], degree=2)
    print(f"ẋ = −x − x³: certified, alpha = {float(frac(good['cubic_damping']['alpha'])):.4f}")
    try:
        sos_lyapunov_certificate(oscillator(-HARDENING), degree=2)
        print("hardening spring with a quadratic V: certified (UNEXPECTED)")
        return 1
    except ValueError:
        print("hardening spring, quadratic V: refused (a degree-2 V cannot follow x⁴)")
    good["hardening_spring"] = sos_lyapunov_certificate(oscillator(-HARDENING), degree=DEGREE)
    c = good["hardening_spring"]
    print(f"hardening spring, V of degree {DEGREE}: certified, alpha = "
          f"{float(frac(c['alpha'])):.4f}; V = " +
          " + ".join(f"{float(frac(t['c'])):.3g}·x^{t['e']}" for t in c["V"]))
    worst = simulate(c)
    print(f"  simulated from {SIM_START}: largest x(t)ᵢ² / bound = {worst:.3f} (≤ 1)")
    if worst > 1:
        print("UNEXPECTED: the simulation exceeds the proved bound")
        return 1
    try:
        sos_lyapunov_certificate(oscillator(HARDENING), degree=DEGREE)
        print("softening spring: certified (UNEXPECTED)")
        return 1
    except ValueError:
        print("softening spring: refused (far from rest it pushes outwards)")
    bad = {}
    b = copy.deepcopy(good["hardening_spring"])
    b["f"][1] = [t for t in b["f"][1] if t["e"] != [3, 0]] + [{"c": rat(HARDENING),
                                                               "e": [3, 0]}]
    bad["softening_spring"] = b  # the same V claimed for the softening spring
    b = copy.deepcopy(good["cubic_damping"])
    b["alpha"] = rat(2 * frac(b["alpha"]))
    bad["decay_too_fast"] = b  # twice the proved rate
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(tampered) {k}" for k in bad]
    ok_all = True
    print()
    for name, res in zip(names, results):
        expected = not name.startswith("(tampered)")
        print(f"{name:32s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in good.items():
            (out / f"valid_sos_lyapunov_{name}.json").write_text(json.dumps(c) + "\n")
        for name, c in bad.items():
            (out / f"invalid_sos_lyapunov_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
