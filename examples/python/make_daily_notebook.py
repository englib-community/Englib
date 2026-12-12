"""Generate Englib_daily_usage.ipynb (plain JSON, no extra package needed).

    python3 make_daily_notebook.py
    jupyter nbconvert --to notebook --execute --inplace Englib_daily_usage.ipynb
"""

import json

cells = []


def md(text: str) -> None:
    cells.append({"cell_type": "markdown", "metadata": {}, "source": text.strip("\n")})


def code(text: str) -> None:
    cells.append({"cell_type": "code", "metadata": {}, "execution_count": None, "outputs": [],
                  "source": text.strip("\n")})


md("""
# Englib in daily use

Check ordinary numpy and scipy results in one line. You compute as usual; Englib proves the
claim again with exact fractions in Lean, or says why it cannot.

Each section has one case that is **proved** and one that is **refused**. The data are
invented but typical.

> A proof covers the stated model and numbers only. Whether the model fits the real
> structure is for the engineer: each proof lists what it still needs.
""")
code("""
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq, minimize
from scipy.integrate import solve_ivp

import _englib_path  # the repository copy; not needed after `pip install ./python`
import englib
""")

md("""
## 1. A frame under wind: displacements

A three-storey shear frame. Each storey is 40 MN/m stiff and 3 m high. The wind loads the
floors with 50, 100 and 150 kN. numpy solves `K u = f`; Englib proves that each floor moves
at most `H/500` (18 mm).
""")
code("""
k = 40e6
K = np.array([[2*k, -k, 0], [-k, 2*k, -k], [0, -k, k]])
f = np.array([50e3, 100e3, 150e3])
u = np.linalg.solve(K, f)
H = 9.0
print("floor displacements (mm):", np.round(u * 1000, 2))
englib.solve(K, f, u, limit=H / 500)
""")
md("""
The top floor moves 17.5 mm, so the stricter limit `H/600` (15 mm) fails. With
`strict=False` you get the answer back instead of an error:
""")
code("""
englib.solve(K, f, u, limit=H / 600, strict=False)
""")

md("""
## 2. The same frame: natural frequencies

Floor masses 30, 30 and 20 t. A fan on the roof runs at 4.5 to 5.5 Hz. Englib proves where
the first three frequencies are, that all are above 2 Hz, and that none is in the fan's band.
""")
code("""
M = np.diag([30e3, 30e3, 20e3])
print("scipy (Hz):", np.sqrt(eigh(K, M, eigvals_only=True)) / (2 * np.pi))
englib.frequencies(K, M, above=2.0, avoid=[(4.5, 5.5)])
""")
code("""
englib.frequencies(K, M, count=0, avoid=[(7.5, 8.0)], strict=False)   # mode 2 is at 7.81 Hz
""")

md("""
## 3. A steel beam: a design formula with a decorator

Write the formula as a plain Python function. `@englib.robust` keeps it a normal function,
and adds `.check()`, which proves the limit for **every** load and span in the ranges, not
just at a few points.
""")
code("""
@englib.robust(w=(20e3, 25e3), L=(5.8, 6.2), high=235e6)
def stress(w, L):
    \"\"\"Bending stress (Pa) of a simply supported IPE 300 (W = 557 cm³), uniform load w (N/m),
    span L (m).\"\"\"
    return w * L**2 / 8 / 557e-6

print(f"{stress(22e3, 6.0) / 1e6:.1f} MPa at w = 22 kN/m, L = 6 m")
stress.check()
""")
md("If the span may reach 6.6 m, the worst case is 244 MPa, and the check refuses:")
code("""
englib.within(stress, w=(20e3, 25e3), L=(5.8, 6.6), high=235e6, strict=False)
""")
md("""
The beam must also not sag too much. Its deflection at mid-span is `5 w L⁴ / (384 E I)`; here
it is divided by the span. It stays below span/200, but not below span/250: the beam is strong
enough, yet too flexible for the stricter limit. The answer says which load would pass.
""")
code("""
def sag(w, L):
    \"\"\"Mid-span deflection divided by the span: IPE 300 (I = 8356 cm⁴), steel (E = 210 GPa).\"\"\"
    return 5 * w * L**3 / (384 * 210e9 * 8356e-8)

englib.within(sag, w=(20e3, 25e3), L=(5.8, 6.2), high=1 / 200)
""")
code("""
englib.within(sag, w=(20e3, 25e3), L=(5.8, 6.2), high=1 / 250, strict=False)
""")

md("""
## 4. A steel column: buckling

A column pinned at both ends buckles at Euler's load `π² E I / L²`. For an HEB 200 about its
weak axis (I = 2003 cm⁴), with a load of 1.0 to 1.2 MN, we want that load to be at least 2.5
times the load. It is, for heights up to 3.5 m; at 4.5 m it is only 1.7 times.
""")
code("""
def buckling_margin(P, L):
    \"\"\"Euler buckling load divided by the load (π taken as 3.14159, a little low: safe).\"\"\"
    return 3.14159**2 * 210e9 * 2003e-8 / L**2 / P

englib.within(buckling_margin, P=(1.0e6, 1.2e6), L=(3.0, 3.5), low=2.5)
""")
code("""
englib.within(buckling_margin, P=(1.0e6, 1.2e6), L=(3.0, 4.5), low=2.5, strict=False)
""")

md("""
## 5. A pipe: friction, and the head the pump must give

Colebrook's equation gives the friction factor of a pipe. `brentq` solves it; Englib proves
that the true solution is within one part in a million and that it is the only one there.
The Swamee–Jain formula is a good estimate (0.25 % off), but it is not a solution to 1e-6.
""")
code("""
def colebrook(lam, eps, D, Re):
    return 1 / np.sqrt(lam) + 2 * np.log10(eps / (3.7 * D) + 2.51 / (Re * np.sqrt(lam)))

pipe = dict(eps=0.045e-3, D=0.2, Re=2e5)
lam = brentq(colebrook, 0.005, 0.1, args=tuple(pipe.values()))
englib.root(colebrook, lam, unique=True, **pipe)
""")
code("""
swamee_jain = 0.25 / np.log10(pipe["eps"] / (3.7 * pipe["D"]) + 5.74 / pipe["Re"]**0.9)**2
englib.root(colebrook, swamee_jain, strict=False, **pipe)
""")
md("""
Then the head lost along 500 m of that pipe (Darcy–Weisbach), for friction factors 0.016 to
0.019 and every speed in the range. The pump gives 7 m. It is enough up to 1.6 m/s, not up to
2 m/s.
""")
code("""
def head_loss(lam, v):
    \"\"\"Head loss (m) of 500 m of 200 mm pipe.\"\"\"
    return lam * 500 / 0.2 * v**2 / (2 * 9.81)

englib.within(head_loss, lam=(0.016, 0.019), v=(1.0, 1.6), high=7.0)
""")
code("""
englib.within(head_loss, lam=(0.016, 0.019), v=(1.0, 2.0), high=7.0, strict=False)
""")

md("""
## 6. Many checks at once

A `with englib.checks()` block runs the checker once for all the checks inside, which is
faster. At the end of the block it raises an error if any check failed.
""")
code("""
with englib.checks() as block:
    englib.solve(K, f, u, limit=H / 500)
    englib.frequencies(K, M, above=2.0)
    stress.check()
block
""")

md("""
## 7. A machine with two controllers: a Lyapunov matrix from an LMI solver

A machine switches between two controllers at any step, `x[k+1] = A₁ x[k]` or `A₂ x[k]`.
Each alone is stable, but that is not enough: switching can make the state grow. A proof is
a matrix `P` with `A_mᵀ P A_m ≼ ρ P` for both modes and some `ρ < 1`, so that `V(x) = xᵀPx`
shrinks at every step whatever the controller. Finding `P` is a linear matrix inequality
(LMI). Solvers (cvxpy, MATLAB, here a small scipy optimisation) return floating-point
numbers.
""")
code("""
A1 = np.array([[0.6, 0.5], [-0.3, 0.7]])
A2 = np.array([[0.7, -0.2], [0.6, 0.5]])
modes = [A1, A2]

iu = np.triu_indices(2)
def sym(v):
    P = np.zeros((2, 2)); P[iu] = v
    return P + np.triu(P, 1).T

# minimise rho subject to P ≽ I and rho P − AᵀPA ≽ 0 for both modes
cons = [{"type": "ineq", "fun": lambda z: min(np.linalg.eigvalsh(sym(z[:-1]) - np.eye(2)))}]
cons += [{"type": "ineq", "fun": lambda z, A=A: min(np.linalg.eigvalsh(
    z[-1] * sym(z[:-1]) - A.T @ sym(z[:-1]) @ A))} for A in modes]
r = minimize(lambda z: z[-1], np.append(np.eye(2)[iu], 2.0), constraints=cons,
             method="SLSQP", options={"maxiter": 2000})
P, rho = sym(r.x[:-1]), r.x[-1]
print("solver: rho =", rho)
print("smallest eigenvalue of rho P − AᵀPA:",
      [f"{min(np.linalg.eigvalsh(rho * P - A.T @ P @ A)):.1e}" for A in modes])
""")
md("""
At its optimum an LMI is singular, and the floating-point answer misses it by a little (the
eigenvalues above are slightly negative). Claiming the solver's rate exactly is therefore
refused, and the checker says why:
""")
code("""
englib.lyapunov(modes, P, rho=rho, strict=False)
""")
md("""
Instead, let Englib round `P` to fractions and choose the rate exactly for the rounded `P`.
The proved rate is a little above the solver's (here by about 3·10⁻⁷), and it is proved:
""")
code("""
p = englib.lyapunov(modes, P)
print("proved rho =", p.value, " solver rho =", rho)
p
""")
md("""
Without a solver at all, `englib.lyapunov(modes)` searches for `P` itself (pure Python, a
few seconds for a few states). Either way, what is proved does not depend on how `P` was
found.
""")

md("""
## What a proof says, and what it does not

Each proof lists what it assumes and what must be checked by other means:
""")
code("""
p = englib.solve(K, f, u, limit=H / 500)
p.evidence
""")
md("""
To keep a record with the calculation, save the certificate: anyone can check it again with
`scripts/englib-check`, without trusting this notebook.
""")
code("""
import tempfile, os
path = os.path.join(tempfile.mkdtemp(), "frame_drift.json")
p.save(path)
print("saved", os.path.getsize(path), "bytes")
""")

nb = {"cells": cells, "metadata": {"kernelspec": {"display_name": "Python 3",
                                                  "language": "python", "name": "python3"},
                                   "language_info": {"name": "python"}},
      "nbformat": 4, "nbformat_minor": 5}
for i, c in enumerate(cells):
    c["id"] = f"cell-{i}"
with open("Englib_daily_usage.ipynb", "w") as fh:
    json.dump(nb, fh, indent=1)
print("wrote Englib_daily_usage.ipynb")
