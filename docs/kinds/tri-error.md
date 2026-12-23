# Tri-error certificates

| `kind` | Claim |
|---|---|
| `"tri-error"` | the energy of the error of an approximate solution on a mesh of triangles is at most `tol²` |

A `tri-error` certificate is like `plate-error`, but on a mesh of triangles, so the region can
have any outline made of straight sides. The model is `−div (a ∇u) + c u = f(x, y)`: steady heat
in a plate, one-group neutron diffusion with a source (`c > 0`), the pressure in a porous medium,
or the twist of a bar (Prandtl's stress function).

**The mesh.** `nodes` are the corner points `[x, y]`. Each entry of `triangles` gives the three
corners of a triangle, as indices into `nodes`, counterclockwise. Side `i` of a triangle goes from
its corner `i` to the next one (`0 → 1`, `1 → 2`, `2 → 0`). Two triangles that share a side must
both have its two corners, in opposite order (no corner of one triangle in the middle of a side
of another).

**Sides on the edge of the region.** Each is listed as a pair `[triangle, side]`, either in
`fixed` (`u = g` there; `g` is a polynomial, 0 if left out) or in `insulated` (nothing flows
across it). A side on the edge that is in neither list is refused. At least one side must be
fixed.

**Materials.** `a`, `c` (0 if left out) and the load `f` are the same everywhere, or are given
triangle by triangle in `aCells`, `cCells` and `fCells`.

**The solution and the flux.** For each triangle there are three polynomials in `x` and `y`: the
finite element solution `uh[k]` and a balanced flux `sx[k]`, `sy[k]`. A polynomial is a list of
rows: row `n` holds the coefficients of `xⁿ y⁰, xⁿ y¹, …`. Schema:
[`schemas/tri-error.schema.json`](../../schemas/tri-error.schema.json); definitions:
`Englib/Core/FiniteElement/DivTri.lean`, `Englib/Core/Poly/Tri.lean`, `Englib/Core/FiniteElement/Tri.lean`,
`Englib/Cert/Core/FiniteElement/TriError.lean`.

**What the checker tests**, exactly, with fractions:
- each triangle has its corners counterclockwise, `a > 0` and `c ≥ 0`;
- in each triangle, `∂sx/∂x + ∂sy/∂y = c uh − f`;
- on each shared side, `uh` is the same seen from both triangles, and so is the flow of the flux
  across it;
- on each insulated side, no flow of the flux across it; on each fixed side, `uh = g`;
- `η² = Σ ∫ |σ − a ∇uh|² / a ≤ tol²` (the integrals over triangles are computed exactly).

**What it proves**: for every solution `u` of the model, the energy of the error
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` is at most `tol²` (the Prager–Synge bound). Here "solution"
has its usual meaning for this kind of equation (the *weak* form): `u` is continuous on each
triangle, its slope has finite energy, `u = g` on the fixed sides, and
`Σ ∫ (a ∇u · ∇v + c u v) = Σ ∫ f v` for every test function `v` that is 0 on the fixed sides. The
slope of `u` may jump between triangles and grow without limit near corners, as it does at the
inner corner of an L-shaped region. This is not a bound at each point.

**The mesh itself.** The checker also proves that no two triangles overlap: for each pair, it
finds a straight line with one triangle on each side (`Englib/Core/FiniteElement/TriCover.lean`). Then the
sums over the triangles are integrals over the region they make up. It also refuses a corner
of one triangle in the middle of a side on the edge (a "hanging" corner). Both checks only
compare triangles that are close (a grid and a sweep, proved to cover every pair), so their
work grows with the number of triangles, not with its square. **Not checked:** that
this region is the right shape, that is, that it matches the drawing of the part. The checker
lists that under "evidence still needed".

**A quantity of interest** (optional `goal`). The energy bound is about the whole region. Often
one number matters most: the torsion constant of a bar, an average temperature, or the average
stress over a small area. Such a number is
`Q(u) = Σ ∫ (weight · u + weightX · ∂u/∂x + weightY · ∂u/∂y)`. `goal` gives:
- the weights, one polynomial per triangle (each list is optional; left out means 0). For an
  average over a few triangles, use `1 / area` on them and `[]` elsewhere;
- the solution of a second problem, the **dual** problem, on the same mesh with the same
  materials: its load is the weights, and it is 0 on the fixed sides. `zh` is its finite element
  solution, `sx`, `sy` its balanced flux, and `tol` its bound;
- the claimed range `[lo, hi]`.

The checker tests the dual problem like the first one (with the weights on the slope as a load:
`sx − weightX` and `sy − weightY` must balance and flow continuously). It computes the estimate
`E = Σ ∫ (weight · uh + weightX · ∂uh/∂x + weightY · ∂uh/∂y + f zh − a ∇uh · ∇zh − c uh zh)`
exactly, and checks `lo ≤ E − tol · goal.tol` and `E + tol · goal.tol ≤ hi`.
**What it proves:** for every solution `u` of the model and every solution of the dual problem,
`Q(u)` lies in `[lo, hi]` (`Englib/Core/FiniteElement/TriGoal.lean`, `Cert.VerifiedTriGoal.within`).
It does not prove that the dual problem has a solution.

**A lower bound** (optional `lower`). The energy bound above is an upper bound. `lower` gives a
test function `w`, one polynomial per triangle, the same on both sides of every shared side and 0
on the fixed sides, and a claimed `lo`. The checker computes exactly
`r = Σ ∫ (f w − a ∇uh · ∇w − c uh w)` and `N = Σ ∫ (a |∇w|² + c w²)`, and checks `r > 0` and
`lo² N ≤ r²`. **What it proves:** for every solution `u`, the energy of the error is at least
`lo²` (`Englib/Core/FiniteElement/TriLower.lean`, `Cert.VerifiedTriLower.energy_ge`): the weak
form gives `Σ ∫ (a ∇e · ∇w + c e w) = r` for the error `e`, and the Cauchy–Schwarz inequality
gives `r² ≤ (energy of e) · N`. A good `w` approximates the error itself; the Python producer
`tri_lower` takes the correction found with quadratic bubbles on the sides and cubic bubbles in
the triangles.

**The effectivity of an error estimate** (optional `recovered`, needs `lower`). Finite element
programs often report a Zienkiewicz–Zhu estimate: a smoothed ("recovered") flux `σ*`,
continuous across the triangles, and `η*² = Σ ∫ |σ* − a ∇uh|² / a`. It is an estimate, not a
bound, and can be far too low near a singularity. `recovered` gives `σ*` (`sx`, `sy`, one
polynomial per triangle; any field is accepted) and a claimed range `effectivity: [lo, hi]` for
the effectivity index `η* / √E`, where `E` is the energy of the error. The checker computes
`η*²` exactly and checks `lo · tol ≤ η*` and `η* ≤ hi · lower.lo`. **What it proves:** for every
solution, `lo² E ≤ η*² ≤ hi² E` (`Cert.VerifiedTriRec.effectivity`). The Python producer
`tri_recovered` builds `σ*` by superconvergent patch recovery (`method="spr"`: a least squares
plane through the slopes at the centroids of the triangles around each corner) or by an
average weighted by area (`"average"`). With a material that changes from triangle to
triangle, a continuous `σ*` is a poor choice; the bound on its effectivity still holds.

**The stress at a point.** At a sharp inner corner the true stress has no upper limit: it is
infinite at the corner point. No check can bound it there. An average over a small area near the
corner is finite, and `goal` bounds it. A real part has a rounded corner (a fillet); bounding its
peak stress needs a mesh of the fillet itself.

The Python producer `tri_error_certificate` builds the flux in three steps:
1. One number per side: how much flows across it. These are chosen close to the flow of
   `a ∇uh` (least squares) so that every triangle is balanced, then made exact along a spanning
   tree of the triangles.
2. In each triangle, the simplest field with exactly those flows (Raviart–Thomas), plus a field
   that carries the rest of the load and nothing across the sides (solved exactly).
3. In each triangle, fields with no divergence and no flow across the sides, fitted to bring it
   closer to `a ∇uh`.

`tri_fem` gives a linear finite element solution, and `tri_grid` cuts a grid of squares into
triangles. `g` may be any polynomial. Where it is not linear, the producer adds a correction to
`uh` on the triangles along the fixed side, so that `uh = g` there exactly. `tri_goal` adds a
`goal` to a certificate: it solves the dual problem, builds its flux and computes the range.
Example: [`tri_angle_torsion.py`](../../examples/python/tri_angle_torsion.py). On the fine mesh,
the torsion constant `J = 2 ∫ φ` is proved to lie in [226,035, 250,087] mm⁴. The average of
`∂φ/∂y` within 5 mm of the inner corner is proved to lie in [−13.6, −6.2] (per unit of shear
modulus times rate of twist). A claim of ±5 for that average on the coarse mesh is refused.
