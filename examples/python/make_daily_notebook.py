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
from scipy.optimize import brentq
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
## 4. Pipe friction: an equation solved by scipy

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
## 5. Many checks at once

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
