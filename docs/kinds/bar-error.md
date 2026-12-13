# Bar-error certificates

| `kind` | Claim |
|---|---|
| `"bar-error"` | a finite element solution on a bar is within a bound of every exact solution, at every point |

A `bar-error` certificate gives the model `−a u'' + c u = load(x)` on `[0, L]` (`a > 0`, `c ≥ 0`,
`load` a polynomial, lowest power first), the finite element `nodes` (from 0, increasing) and
`values` (the program's solution, joined by straight lines, whose first and last values are the
fixed end values), and a bound `tol`. Schema:
[`schemas/bar-error.schema.json`](../../schemas/bar-error.schema.json); definitions:
`Englib/Core/FiniteElement/Bar.lean`, `Englib/Cert/Core/FiniteElement/BarError.lean`.

**What it proves**: every exact solution `u` (twice differentiable, with a continuous second
derivative) is within `tol` of the finite element solution at every point of the bar. The checker
builds, with exact fractions, a flux `σ` with `σ' = c u_h − load` on each element, continuous at
the nodes. Then `η² = Σ ∫ (σ − a u_h')² / a` bounds the energy of the error (Prager and Synge,
1947), and `L η² / (2a) ≤ tol²` gives the bound at every point. For plates, see
`plate-error`; for solids made of bricks, `brick-error`; for meshes of triangles, `tri-error`.
