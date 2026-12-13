#!/usr/bin/env python3
"""Englib in daily use: check ordinary numpy and scipy calculations in one line each.

Everyday engineering checks: a frame under wind, a steel beam, a column, a pipe, power
dispatch and a water tank. Each has a case that is proved and a case that is refused
(and why). All data are invented, but typical. The guide is docs/daily-usage.md.

    python3 daily_usage.py

Question: Everyday checks in a few lines each: a beam, a column, a pipe, a frame, a tank, power
    plants
Topic: Start here
"""

from __future__ import annotations

import sys

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import eigh
from scipy.optimize import brentq, minimize

import _englib_path  # noqa: F401  (repository copy of the library)
import englib

results = []          # (name, expected to pass, passed)


def case(name: str, expect: bool, run) -> None:
    """Run one check and print its outcome."""
    try:
        p = run()
        ok = p.ok
        print(f"{'PROVED    ' if ok else 'NOT PROVED'} {name}\n           {p.summary}")
    except englib.NotProven as e:
        ok = False
        print(f"NOT PROVED {name}\n           {e.proof.error}")
    results.append((name, expect, ok))


# 1. A three-storey frame under wind: displacements (numpy.linalg.solve) -----------------------
# Storey stiffness 40 MN/m, floor loads 50, 100 and 150 kN (bottom to top), 3 m storeys.
k = 40e6
K = np.array([[2 * k, -k, 0], [-k, 2 * k, -k], [0, -k, k]])
f = np.array([50e3, 100e3, 150e3])
u = np.linalg.solve(K, f)                              # the ordinary calculation
H = 9.0                                                # building height, m
case("frame: every floor moves at most H/500 = 18 mm", True,
     lambda: englib.solve(K, f, u, limit=H / 500))
case("frame: every floor moves at most H/600 = 15 mm (the top moves 17.5 mm)", False,
     lambda: englib.solve(K, f, u, limit=H / 600))

# 2. The same frame: natural frequencies (scipy.linalg.eigh) ----------------------------------
M = np.diag([30e3, 30e3, 20e3])                        # floor masses, kg
freqs = np.sqrt(eigh(K, M, eigvals_only=True)) / (2 * np.pi)
case("frame: first frequency above 2 Hz, none in a fan's band 4.5-5.5 Hz", True,
     lambda: englib.frequencies(K, M, above=2.0, avoid=[(4.5, 5.5)]))
case("frame: none in a fan's band 7.5-8.0 Hz (the second mode is at 7.81 Hz)", False,
     lambda: englib.frequencies(K, M, count=0, avoid=[(7.5, 8.0)]))


# 3. A steel beam: bending stress for every load and span in range (decorator) ----------------
@englib.robust(w=(20e3, 25e3), L=(5.8, 6.2), high=235e6)
def stress(w, L):
    """Bending stress (Pa) of a simply supported IPE 300 (W = 557 cm³) under a uniform load
    w (N/m) over a span L (m)."""
    return w * L ** 2 / 8 / 557e-6


@englib.robust(w=(20e3, 25e3), L=(5.8, 6.6), high=235e6)
def stress_longer(w, L):
    """The same beam, but the span may reach 6.6 m."""
    return w * L ** 2 / 8 / 557e-6


print(f"stress at w = 22 kN/m, L = 6 m: {stress(22e3, 6.0) / 1e6:.1f} MPa (a plain number)")
case("beam: stress at most 235 MPa for w in 20-25 kN/m, L in 5.8-6.2 m", True, stress.check)
case("beam: the same with spans up to 6.6 m (244 MPa at the worst)", False, stress_longer.check)



# The same beam must not sag too much: deflection 5 w L⁴ / (384 E I), as a share of the span.
@englib.robust(w=(20e3, 25e3), L=(5.8, 6.2), high=1 / 200)
def sag(w, L):
    """Mid-span deflection divided by the span, IPE 300 (I = 8356 cm⁴), steel E = 210 GPa."""
    return 5 * w * L ** 3 / (384 * 210e9 * 8356e-8)


@englib.robust(w=(20e3, 25e3), L=(5.8, 6.2), high=1 / 250)
def sag_strict(w, L):
    """The same, with the stricter limit span / 250."""
    return 5 * w * L ** 3 / (384 * 210e9 * 8356e-8)


case("beam: deflection at most span/200", True, sag.check)
case("beam: deflection at most span/250 (span/226 at the worst)", False, sag_strict.check)


# A steel column, pinned at both ends: Euler's buckling load π² E I / L², at least 2.5 times
# the load P. HEB 200 about its weak axis (I = 2003 cm⁴).
@englib.robust(P=(1.0e6, 1.2e6), L=(3.0, 3.5), low=2.5)
def buckling_margin(P, L):
    """Euler buckling load divided by the load (π taken as 3.14159, a little low: safe)."""
    return 3.14159 ** 2 * 210e9 * 2003e-8 / L ** 2 / P


@englib.robust(P=(1.0e6, 1.2e6), L=(3.0, 4.5), low=2.5)
def buckling_margin_tall(P, L):
    """The same column, up to 4.5 m tall."""
    return 3.14159 ** 2 * 210e9 * 2003e-8 / L ** 2 / P


case("column: buckling load at least 2.5 times the load, heights 3.0-3.5 m", True,
     buckling_margin.check)
case("column: the same up to 4.5 m (only 1.7 times at the worst)", False,
     buckling_margin_tall.check)

# 4. Pipe friction: the Colebrook equation (scipy.optimize.brentq) ----------------------------
def colebrook(lam, eps, D, Re):
    """Colebrook's equation for the friction factor lam: 0 at the solution."""
    return 1 / np.sqrt(lam) + 2 * np.log10(eps / (3.7 * D) + 2.51 / (Re * np.sqrt(lam)))


pipe = dict(eps=0.045e-3, D=0.2, Re=2e5)               # steel pipe, 200 mm, turbulent
lam = brentq(colebrook, 0.005, 0.1, args=tuple(pipe.values()))
swamee_jain = 0.25 / np.log10(pipe["eps"] / (3.7 * pipe["D"]) + 5.74 / pipe["Re"] ** 0.9) ** 2
case(f"pipe: brentq's friction factor {lam:.6f} solves Colebrook (to 1e-6, only solution)",
     True, lambda: englib.root(colebrook, lam, unique=True, **pipe))
case(f"pipe: the Swamee-Jain value {swamee_jain:.6f} solves Colebrook (to 1e-6)", False,
     lambda: englib.root(colebrook, swamee_jain, **pipe))



# The head lost in 500 m of that pipe (Darcy-Weisbach, λ L / D · v² / 2g) stays below the 7 m the
# pump gives, for friction factors 0.016-0.019 (Colebrook over the flow range) and every speed.
@englib.robust(lam=(0.016, 0.019), v=(1.0, 1.6), high=7.0)
def head_loss(lam, v):
    """Head loss (m) of 500 m of 200 mm pipe."""
    return lam * 500 / 0.2 * v ** 2 / (2 * 9.81)


@englib.robust(lam=(0.016, 0.019), v=(1.0, 2.0), high=7.0)
def head_loss_fast(lam, v):
    """The same, with speeds up to 2 m/s."""
    return lam * 500 / 0.2 * v ** 2 / (2 * 9.81)


case("pipe: head loss at most 7 m (the pump's head), speeds 1.0-1.6 m/s", True, head_loss.check)
case("pipe: the same up to 2 m/s (9.7 m at the worst)", False, head_loss_fast.check)

# 5. Power dispatch: the cheapest plan (scipy.optimize.linprog) -------------------------------
# Three plants at 20, 35 and 50 €/MWh, up to 200, 250 and 300 MW; demand 500 MW.
cost = [20, 35, 50]
cap = dict(A_ub=np.eye(3), b_ub=[200, 250, 300])
demand = dict(A_eq=[[1, 1, 1]], b_eq=[500])
case("dispatch: scipy's plan is the cheapest", True,
     lambda: englib.linprog(cost, **cap, **demand))
case("dispatch: a hand-made plan (200, 0, 300 MW) is the cheapest", False,
     lambda: englib.linprog(cost, **cap, **demand, result=[200, 0, 300]))


# 6. A water tank filling up (scipy.integrate.solve_ivp) --------------------------------------
# Area 2 m², outlet 0.01 m² (flow a √(2 g h)), inflow q; level h(0) = 0.2 m; overflow at 1.5 m.
def tank(t, y, q):
    """The level h changes by (inflow − outflow) / area."""
    return [(q - 0.01 * np.sqrt(2 * 9.81 * y[0])) / 2.0]


for q, expect in ((0.05, True), (0.06, False)):
    sol = solve_ivp(tank, (0, 600), [0.2], args=(q,), max_step=10, rtol=1e-10, atol=1e-12)
    top = sol.y[0].max()
    case(f"tank: inflow {q * 1000:.0f} L/s, level stays below 1.5 m over 10 minutes "
         f"(computed top {top:.3f} m)", expect,
         lambda sol=sol, q=q: englib.ivp(tank, sol, q=q, high=[1.5], names=["h"]))

# 7. Two controllers switched at any step: a Lyapunov matrix from an LMI solver ---------------
A1 = np.array([[0.6, 0.5], [-0.3, 0.7]])
A2 = np.array([[0.7, -0.2], [0.6, 0.5]])
modes = [A1, A2]
iu = np.triu_indices(2)


def sym(v):
    """The symmetric 2 × 2 matrix with upper triangle v."""
    S = np.zeros((2, 2))
    S[iu] = v
    return S + np.triu(S, 1).T


# minimise rho subject to P ≽ I and rho P − AᵀPA ≽ 0 in both modes (an LMI, floating point)
lmi = [{"type": "ineq", "fun": lambda z: min(np.linalg.eigvalsh(sym(z[:-1]) - np.eye(2)))}]
lmi += [{"type": "ineq", "fun": lambda z, A=A: min(np.linalg.eigvalsh(
    z[-1] * sym(z[:-1]) - A.T @ sym(z[:-1]) @ A))} for A in modes]
r = minimize(lambda z: z[-1], np.append(np.eye(2)[iu], 2.0), constraints=lmi, method="SLSQP",
             options={"maxiter": 2000})
P, rho = sym(r.x[:-1]), r.x[-1]
case(f"switching: the solver's P with its own rate {rho:.7f}", False,
     lambda: englib.lyapunov(modes, P, rho=rho))
case("switching: the solver's P, rounded, with the rate chosen exactly", True,
     lambda: englib.lyapunov(modes, P))
case("switching: no solver, Englib finds P", True, lambda: englib.lyapunov(modes))

# Many checks with one call of the checker: a block ------------------------------------------
with englib.checks() as block:
    englib.solve(K, f, u, limit=H / 500)
    stress.check()
    englib.frequencies(K, M, above=2.0)
print("\none block, one checker run:\n" + str(block))

bad = [n for n, e, ok in results if e != ok]
print("\nall results as expected" if not bad else f"\nUNEXPECTED: {bad}")
sys.exit(1 if bad else 0)
