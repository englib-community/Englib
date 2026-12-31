#!/usr/bin/env python3
"""The solver of the heated plate example: writes ``heated_plate.vtu`` with scikit-fem and meshio.

Englib does not need this program or these packages: ``examples/python/heated_plate.py`` reads the
file. It is here to show where the file comes from.

    pip install scikit-fem meshio
    python3 heated_plate_solver.py heated_plate.vtu          # squares of 0.5 cm
    python3 heated_plate_solver.py heated_plate.vtu 0.25     # another size
"""

import sys

import meshio
import numpy as np
from skfem import Basis, BilinearForm, ElementTriP1, LinearForm, MeshTri, condense, solve
from skfem.helpers import dot, grad

STEP = float(sys.argv[2]) if len(sys.argv) > 2 else 0.5     # cm, size of the squares that are cut into triangles
WIDTH, HEIGHT = 10, 6           # cm
SHEET = 2.0 * 0.2               # W/K, conductivity (W/(cm K)) times thickness (cm)
POWER, SIDE = 20.0, 2.0         # W, and cm: the heater is a square from (6, 2) to (8, 4)


@BilinearForm
def conduction(u, v, _):
    return SHEET * dot(grad(u), grad(v))


@LinearForm
def heat(v, w):
    x, y = w.x
    on = (x > 6) & (x < 8) & (y > 2) & (y < 4)
    return POWER / SIDE ** 2 * on * v


mesh = MeshTri.init_tensor(np.arange(0, WIDTH + STEP / 2, STEP),
                            np.arange(0, HEIGHT + STEP / 2, STEP))
basis = Basis(mesh, ElementTriP1())
cooled = basis.get_dofs(lambda x: x[0] == 0)
rise = solve(*condense(conduction.assemble(basis), heat.assemble(basis), D=cooled))
points = np.vstack([mesh.p, np.zeros(mesh.p.shape[1])]).T
meshio.write(sys.argv[1], meshio.Mesh(points, [("triangle", mesh.t.T)], point_data={"rise": rise}))
print(f"{mesh.t.shape[1]} triangles, greatest rise {rise.max():.3f} K")
