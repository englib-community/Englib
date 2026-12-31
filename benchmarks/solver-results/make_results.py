#!/usr/bin/env python3
"""Solvers of the heated plate, one right and others each with one mistake; they write ``results/``.

The mistakes are those that people make: a support that is too soft, a wrong material in one group
of elements, a rounded unit conversion, a loop that ends one element early. Each program runs without a
warning and gives a smooth, plausible temperature field. Needs numpy and scipy.

    python3 make_results.py
"""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import spsolve, spsolve_triangular

HERE = Path(__file__).resolve().parent
WIDTH, HEIGHT = 10, 6                   # cm
CONDUCTIVITY, THICKNESS = 2.0, 0.2      # W/(cm K), cm
POWER, AREA = 20.0, 4.0                 # W, cm²; the heater is the square from (6, 2) to (8, 4)
STEPS = (1.0, 0.5, 0.25)                # cm

#: Each solver: its mistake in words (None: right), and its settings.
SOLVERS = {
    "right": (None, {}),
    "soft-support": ("the support is a spring of 2 W/(cm K) per cm of edge, meant to be stiff",
                     {"spring": 2.0}),
    "wrong-group": ("the first centimetre of the plate has the conductivity of another alloy",
                    {"strip": 1.6}),
    "inch-area": ("the area of the heater was converted from 0.63 square inches",
                  {"area": 0.63 * 2.54 ** 2}),
    "typing-error": ("a typing error makes the plate conduct 10 % less along its width",
                     {"across": 0.9}),
    "lost-row": ("a loop ends one element early: the last row of elements is missing",
                 {"lost_row": True}),
    "stopped-early": ("the iteration stops when one sweep changes no value by more than 0.001 K",
                      {"smallest_change": 1e-3}),
    "peak-reported": ("the field is right, but the number reported is the value at the centre",
                      {"peak": True}),
}


def solve(h, *, spring=None, strip=CONDUCTIVITY, area=AREA, across=1.0, lost_row=False,
          smallest_change=None, peak=False):
    """The mesh, the temperature rise at the nodes, and the number the program reports."""
    nx, ny = round(WIDTH / h), round(HEIGHT / h)
    x, y = (v.ravel() for v in np.meshgrid(h * np.arange(nx + 1), h * np.arange(ny + 1),
                                           indexing="ij"))
    corner = np.array([i * (ny + 1) + j for i in range(nx) for j in range(ny)])
    a, b, c, d = corner, corner + ny + 1, corner + ny + 2, corner + 1
    tris = np.concatenate([np.stack([a, b, c], 1), np.stack([a, c, d], 1)])
    X, Y = x[tris], y[tris]
    gx = np.stack([Y[:, 1] - Y[:, 2], Y[:, 2] - Y[:, 0], Y[:, 0] - Y[:, 1]], 1) / h ** 2
    gy = np.stack([X[:, 2] - X[:, 1], X[:, 0] - X[:, 2], X[:, 1] - X[:, 0]], 1) / h ** 2
    mx, my = X.mean(1), Y.mean(1)
    sheet = np.where(mx < 1, strip, CONDUCTIVITY) * THICKNESS * h ** 2 / 2
    if lost_row:
        sheet = np.where(my > HEIGHT - h, 0, sheet)
    K = sheet[:, None, None] * (gx[:, :, None] * gx[:, None, :]
                                + across * gy[:, :, None] * gy[:, None, :])
    n = len(x)
    rows, columns = np.repeat(tris, 3, 1).ravel(), np.tile(tris, 3).ravel()
    A = sp.csr_matrix((K.ravel(), (rows, columns)), (n, n))
    heated = (mx > 6) & (mx < 8) & (my > 2) & (my < 4)
    load = np.zeros(n)
    np.add.at(load, tris[heated], POWER / area * h ** 2 / 6)
    edge = x == 0
    if spring is not None:
        A = A + sp.diags(np.where(edge, spring * h * np.where((y == 0) | (y == HEIGHT), 0.5, 1), 0))
        free = np.ones(n, bool)
    else:
        free = ~edge
    if lost_row:
        free &= y < HEIGHT - h / 2
    u = np.zeros(n)
    B = A[free][:, free].tocsc()
    if smallest_change is None:
        u[free] = spsolve(B, load[free])
    else:                                           # Gauss–Seidel sweeps from 0
        lower, upper = sp.tril(B).tocsr(), sp.triu(B, 1)
        now, change = np.zeros(B.shape[0]), 1.0
        while change > smallest_change:
            new = spsolve_triangular(lower, load[free] - upper @ now)
            change, now = np.abs(new - now).max(), new
        u[free] = now
    if lost_row:                                    # shown with the value of the row below
        top = y > HEIGHT - h / 2
        u[top] = u[np.flatnonzero(top) - 1]
    middle = u[(x == 7) & (y == 3)][0]
    average = u[tris[heated]].mean(1).sum() * h ** 2 / 2 / AREA
    return x, y, tris, u, float(middle if peak else average)


def write_vtu(path, x, y, tris, u):
    """A plain text ``.vtu`` file with the field ``rise``."""
    def array(kind, name, values, n=1):
        return (f'<DataArray type="{kind}" Name="{name}" NumberOfComponents="{n}" format="ascii">'
                f'{" ".join(values)}</DataArray>\n')
    points = [f"{a:g} {b:g} 0" for a, b in zip(x, y)]
    path.write_text(
        '<?xml version="1.0"?>\n<VTKFile type="UnstructuredGrid" version="0.1" '
        f'byte_order="LittleEndian">\n<UnstructuredGrid><Piece NumberOfPoints="{len(x)}" '
        f'NumberOfCells="{len(tris)}">\n<Points>{array("Float64", "Points", points, 3)}</Points>\n'
        f'<Cells>{array("Int32", "connectivity", map(str, tris.ravel()))}'
        f'{array("Int32", "offsets", (str(3 * k + 3) for k in range(len(tris))))}'
        f'{array("UInt8", "types", ["5"] * len(tris))}</Cells>\n'
        f'<PointData>{array("Float64", "rise", (f"{v:.10g}" for v in u))}</PointData>\n'
        '</Piece></UnstructuredGrid></VTKFile>\n')


def main() -> None:
    out = HERE / "results"
    out.mkdir(exist_ok=True)
    table = {}
    for name, (mistake, settings) in SOLVERS.items():
        reported = []
        for h in STEPS:
            x, y, tris, u, number = solve(h, **settings)
            reported.append(round(number, 6))
        write_vtu(out / f"{name}.vtu", x, y, tris, u)      # the finest mesh
        table[name] = {"mistake": mistake, "steps": list(STEPS), "reported": reported}
        print(f"{name:14s} {reported}")
    (out / "reported.json").write_text(json.dumps(table, indent=1) + "\n")


if __name__ == "__main__":
    main()
