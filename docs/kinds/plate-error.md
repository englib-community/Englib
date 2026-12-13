# Plate-error certificates

| `kind` | Claim |
|---|---|
| `"plate-error"` | the energy of the error of a finite element solution on a rectangular plate is at most `tol²` |

A `plate-error` certificate is for `−a (∂²u/∂x² + ∂²u/∂y²) + c u = f(x, y)` on a rectangle:
steady heat in a plate, a membrane under pressure, or a bar in torsion (`c = 0`); one-group
neutron diffusion with a source, a cooling fin, or a membrane on springs (`c > 0`, field `c`, 0
if left out). For a plate of several materials (fuel and reflector, steel and copper), the
optional fields `aCells`, `cCells` and `fCells` give `a`, `c` and the load cell by cell
(`aCells[i][j]` is for cell `(i, j)`); they replace `a`, `c` and `f`. Each edge is either held at
`u = g` (a polynomial, field `g`, 0 if left out) or insulated: no flow across it (list it in
`insulated`, among `"left"`, `"right"`, `"bottom"`, `"top"`). At least one edge must be held.

**Other shapes.** The plate can be any set of grid cells: an L shape, a plate with holes or
notches. `cells[i][j]` says whether cell `(i, j)` is part of the plate (all cells if left out).
Each side of a cell can be held or insulated on its own: `insulatedX[i][j]` is for the side on the
line `x = xᵢ` in row `j`, and `insulatedY[i][j]` for the side on the line `y = yⱼ` in column `i`
(`true` = insulated). These flags matter only on the boundary of the plate: an outer edge, or a
side next to a hole. So one edge can be held on one part and insulated on another. Each connected
part of the plate needs at least one held side.
It gives `a`, the load `f`, the grid lines `x` and `y`, and for each cell `(i, j)` three
polynomials in `x` and `y`: the finite element solution `uh[i][j]` and a balanced flux
`sx[i][j]`, `sy[i][j]`. A polynomial is a list of rows: row `k` holds the coefficients of
`xᵏ y⁰, xᵏ y¹, …`. Schema: [`schemas/plate-error.schema.json`](../../schemas/plate-error.schema.json);
definitions: `Englib/Core/Poly/Two.lean`, `Englib/Core/FiniteElement/Plate.lean`,
`Englib/Cert/Core/FiniteElement/PlateError.lean`.

**What the checker tests**, exactly, on the cells of the plate: `uh` is continuous and equals
`g` on the held sides; in each cell `∂sx/∂x + ∂sy/∂y = c uh − f`; `sx` is continuous across
vertical sides and `sy` across horizontal ones, and the normal part of the flux is 0 on the
insulated sides; `η² = Σ ∫ ((sx − a ∂uh/∂x)² + (sy − a ∂uh/∂y)²) / a ≤ tol²`.

**What it proves**: for every exact solution `u`, the energy of the error
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` is at most `tol²` (Prager and Synge, 1947). The solution
may be given cell by cell, with the same value and the same flow `a ∂u/∂n` on both sides of
every cell side. Its slope may jump where the material changes, as long as that line is a grid
line. Its slope may also grow without limit at a corner of a cell, as long as it grows more
slowly than `1/r` (`r` is the distance to the corner). Real solutions do this at the corners of
a plate under a uniform load, at the inner corner of an L shape or a hole, where an edge
changes from held to insulated, and at the tip of a cut. Each such point must be a node of the
grid. This is not a bound at each point. A point load inside a cell is not covered. With bilinear elements, `g` must be a straight line along each
held side.

The Python producer `plate_error_certificate` builds the flux in three steps. First, one number
per cell side: how much flows across it. These are chosen close to the flow of `uh` (least
squares) so that every cell is balanced, then made exact along a spanning tree of the cells.
Second, in each cell, a flux with exactly those flows across its sides and the right divergence.
Third, the curl of a fitted biquadratic `ψ`, kept constant along each insulated stretch, brings
it closer to `a ∇uh`. The balance holds exactly whatever `ψ` is.

**A quantity of interest** (optional `goal`). An energy bound says nothing about the error at
one point in 2D. But one number from the solution often matters most: the average temperature
over a region, or the average flux in a fuel zone. Such a number is `J(u) = Σ ∫ weight · u` over
the cells. `goal` gives the `weight` (one polynomial per cell; for an average, `1 / area` on the
region's cells and `[]` elsewhere), and a solution of a second problem, the **dual** problem
`−a Δz + c z = weight`, with the same grid, materials and edges, and its held edges at 0: its
finite element solution `zh` and a balanced flux `tx`, `ty`. It also gives the claimed range
`[lo, hi]`.

The checker tests the dual problem like the first one. Then it computes, exactly,
`J_h = Σ ∫ (weight · uh + f · zh − a ∇zh · ∇uh − c zh uh)`, and checks that `J_h` lies in
`[lo, hi]` with room `m` on both sides, where `η² η*² ≤ m²` (the two energy bounds).
It proves that for every exact solution `u` and every exact dual solution `z` (both of the kind
above), `J(u)` lies in `[lo, hi]` (`Core.FiniteElement.PlateGoal`, `Cert.VerifiedPlateGoal.within`).
It does not prove that the exact dual solution exists. The Python helper `plate_goal` adds a goal to a certificate.
