# Brick-error certificates

| `kind` | Claim |
|---|---|
| `"brick-error"` | the energy of the error of an approximate 3D solution is at most `tol²` |

A `brick-error` certificate is the 3D version of `plate-error`. The model is
`−a (∂²u/∂x² + ∂²u/∂y² + ∂²u/∂z²) + c u = f(x, y, z)` in a solid: steady heat in a block,
one-group neutron diffusion with a source (`c > 0`), or the pressure in a porous medium.

**The solid.** The grid planes `x`, `y` and `z` cut space into bricks. `cells[i][j][k]` says
whether brick `(i, j, k)` is part of the solid (all bricks if left out). So the solid can be an
L-shaped beam, or a block with a channel through it.

**Materials.** `a`, `c` (0 if left out) and the load `f` are the same everywhere. For several
materials (fuel and reflector, steel and copper), `aCells`, `cCells` and `fCells` give them brick
by brick; they replace `a`, `c` and `f`.

**Faces.** Each face on the boundary of the solid is either held at `u = g` (a polynomial, field
`g`, 0 if left out) or insulated: nothing flows across it. Name the insulated outer faces in
`insulated`, among `"xMin"`, `"xMax"`, `"yMin"`, `"yMax"`, `"zMin"`, `"zMax"`. Or set them face by
face: `insulatedX[i][j][k]` is for the face on the plane `x = xᵢ` at `(j, k)`; `insulatedY` and
`insulatedZ` work the same way. These flags matter only on the boundary of the solid. At least
one face must be held.

**The solution and the flux.** For each brick there are four polynomials in `x`, `y`, `z`: the
finite element solution `uh[i][j][k]` and a balanced flux `sx`, `sy`, `sz`. A polynomial is a list
over the powers of `x`. Entry `n` is a list of rows, and row `m` holds the coefficients of
`xⁿ yᵐ z⁰, xⁿ yᵐ z¹, …`. Schema:
[`schemas/brick-error.schema.json`](../../schemas/brick-error.schema.json); definitions:
`Englib/Core/Poly/Three.lean`, `Englib/Core/FiniteElement/DivBox.lean`, `Englib/Core/FiniteElement/Brick.lean`,
`Englib/Cert/Core/FiniteElement/BrickError.lean`.

**What the checker tests**, exactly, on the bricks of the solid:
- `uh` is continuous, and equals `g` on the held faces;
- in each brick, `∂sx/∂x + ∂sy/∂y + ∂sz/∂z = c uh − f`;
- the normal part of the flux is the same on both sides of each inner face, and 0 on the
  insulated faces;
- `η² = Σ ∫ |σ − a ∇uh|² / a ≤ tol²`.

**What it proves**: for every exact solution `u`, the energy of the error
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` is at most `tol²` (Prager and Synge, 1947). The solution
may be given brick by brick, with the same value and the same flow `a ∂u/∂n` on both sides of
every face. So its slope may jump where the material changes, as long as that is a grid plane.
Its slope may also grow without limit along the edges and at the corners of the bricks, as long
as it grows more slowly than `1/ρ` (`ρ` is the distance to the edge or corner). Real solutions do
this along the inner edge of an L-shaped beam, at a re-entrant corner, and where a face changes
from held to insulated. This is not a bound at each point. With trilinear elements, `g` must be
bilinear on each held face (a constant or a linear `g` is fine).

The Python producer `brick_error_certificate` builds the flux in three steps:
1. One number per face: how much flows across it. These are chosen close to the flow of `uh`
   (least squares) so that every brick is balanced, then made exact along a spanning tree of
   the bricks.
2. In each brick, a flux with exactly those flows across its faces and the right divergence.
3. In each brick, fields with no divergence and no flow across the faces, fitted to bring it
   closer to `a ∇uh`.

`brick_fem` gives the finite element solution. A quantity of interest (`goal`) is not available
yet for bricks. Example: [`brick_source_block.py`](../../examples/python/brick_source_block.py).
