# Tet-error certificates

| `kind` | Claim |
|---|---|
| `"tet-error"` | the energy of the error of an approximate solution in a solid made of tetrahedra is at most `tol²` |

A `tet-error` certificate is like `tri-error`, but for a solid part in three dimensions. The model
is `−div (a ∇u) + c u = f`: steady heat in a part (`u` the temperature, `a` the conductivity, `f`
the heat made per volume), or the pressure in a porous block.

**The mesh.** `nodes` are the corner points `[x, y, z]`. Each entry of `tetrahedra` gives four
corners, as indices into `nodes`, in an order with a signed volume above 0:
`(P₁ − P₀) · ((P₂ − P₀) × (P₃ − P₀)) > 0`. Face `i` of a tetrahedron is the one opposite its corner
`i`. Two tetrahedra that share a face must both have its three corners.

**The surface.** Every face that no other tetrahedron shares is on the surface, and must be in one
of four lists:
- `fixed`: groups of faces, each with a `value`: `u = value` there. An optional `slope`
  `[sx, sy, sz]` makes it `value + sx x + sy y + sz z`;
- `inflow`: for each face, the amount that enters through it, spread evenly over the face (for
  heat, a power, not a power per area);
- `insulated`: nothing flows across the face;
- `exchange`: the face loses heat to its surroundings, or takes heat from them. What flows in is
  `value · (outside − u)`, spread over the face (Newton's law of cooling). `outside` is the
  temperature of the air, and `value` is for the whole face: the film coefficient times the area.

A face in none of them is refused. At least one face must be fixed or exchange.

**Materials and load.** `a`, `c` (0 if left out) and `f` are the same everywhere, or are given
tetrahedron by tetrahedron in `aCells`, `cCells` and `fCells`.

**The solution and the flux.** `u` holds one value per node: the solution of a finite element
program with linear elements. `flow` holds four numbers per tetrahedron: how much of a balanced flux
`σ ≈ a ∇u` goes out through each face. The checker builds the polynomials from these numbers: the
linear function with these node values, and the simplest field with these flows and the right
divergence (Raviart–Thomas; when `c` is not 0, plus a part with no flow across the faces). Schema:
[`schemas/tet-error.schema.json`](../../schemas/tet-error.schema.json); definitions:
`Englib/Core/FiniteElement/DivTet.lean`, `Englib/Core/Poly/Tet.lean`,
`Englib/Core/FiniteElement/Tet.lean`, `Englib/Cert/Core/FiniteElement/TetError.lean`.

**What the checker tests**, exactly, with fractions:
- the signed volume of each tetrahedron is above 0, `a > 0` and `c ≥ 0`;
- in each tetrahedron, `div σ = c uh − f`;
- on each shared face, `uh` is the same seen from both tetrahedra, and so is the flow of `σ`;
- on each fixed face, `uh` is the given value; on each other face of the surface, `σ` carries
  exactly the given inflow (0 where insulated); on a face in `exchange`, `value > 0`;
- `η² = Σ ∫ |σ − a ∇uh|² / a ≤ tol²` (the integrals over the tetrahedra are computed exactly).
  On each face in `exchange`, `σ` may carry any flow: its difference from `value · (outside − uh)` is
  squared, divided by `value`, averaged over the face and added to `η²`.

**What it proves**: for every solution `u` of the model, the energy of the error
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` is at most `tol²` (the Prager–Synge bound,
`Cert.VerifiedTetError.energy_le`). On the left, each face in `exchange` adds `value` times the
average of `(u − u_h)²` on it. "Solution" has its usual meaning for this kind of equation (the
*weak* form): `u` is continuous on each tetrahedron, its slope has finite energy, it takes the given
values on the fixed faces, and `Σ ∫ (a ∇u · ∇v + c u v) = Σ ∫ f v + (the inflow weighted by v)` for
every test function `v` that is 0 on the fixed faces (with the exchange on both sides). The
slope of `u` may grow without limit near edges and corners. This is not a bound at each point.

**The mesh itself.** The checker also proves that no two tetrahedra overlap: for each pair of close
ones it finds a plane with one of them on each side (`Englib/Core/FiniteElement/TetCover.lean`). So
the sums over the tetrahedra are integrals over the solid they make up. It refuses a *hidden
crack*: two faces of the surface that lie on each other. This happens when two parts were meshed one
by one and their faces do not match; the mesh then has a cut where the part has none.
**Not checked:** that this solid is the right shape, that is, that it matches the drawing of the
part. The checker lists that under "evidence still needed".

**A quantity of interest** (optional `goal`). Often one number matters most: the average temperature
of the face a chip sits on, or of a small volume. Such a number is
`Q(u) = Σ ∫ (weight · u + weightSlope · ∇u)`, plus each `faceWeight` times the average of `u` on
its face. `goal` gives:
- the weights: `weight` (one number per tetrahedron), `weightSlope` (three numbers per
  tetrahedron), `faceWeight` (faces of the surface that are not fixed). Each is optional;
- the solution of a second problem, the **dual** problem, on the same mesh with the same materials:
  its load is the weights, and it is 0 on the fixed faces. `z` holds its node values, `flow` the
  flows of its balanced flux (less `weightSlope`), and `tol` its bound;
- the claimed range `[lo, hi]`.

The checker tests the dual problem like the first one, computes an estimate of `Q(u)` exactly, and
checks that `[lo, hi]` holds the estimate with room `tol · goal.tol` on both sides. **What it
proves:** for every solution `u` of the model and every solution of the dual problem, `Q(u)` lies in
`[lo, hi]` (`Englib/Core/FiniteElement/TetGoal.lean`, `Cert.VerifiedTetGoal.within`). It does not
prove that the dual problem has a solution.

**A conductivity that depends on the temperature** has a kind of its own,
[`nonlinear-tet-error`](nonlinear-tet-error.md).

**Not covered yet**: heat lost by radiation, a film coefficient that depends on the temperature, a
load that varies inside a tetrahedron, and elements other than linear ones.
For displacements and stresses, see [`elastic-tet-error`](elastic-tet-error.md); for a temperature
that changes with time, [`tet-heat-error`](tet-heat-error.md).

The Python producer: `tet_grid` cuts a grid of boxes into tetrahedra, `tet_fem` gives a linear
finite element solution, `tet_error_certificate` builds the certificate from node values (its own, or
those of another solver), and `tet_goal` adds a quantity of interest. `tet_spread` shares a total
inflow, or an average, out over several faces, and `tet_film` gives the exchange of several faces
from a film coefficient. The flux is the closest one of its kind to `a ∇uh`
when scipy is installed, and one nearly as close otherwise. `inp_tetrahedra` reads the mesh, sets
and surfaces of an Abaqus or CalculiX input file (`.inp`), and `faces_between` gives the faces of a
node set. `read_frd` and `frd_values` read the temperatures that CalculiX computed on that mesh
(`.frd`, text or binary), so its own result gets the proved bound:
[`calculix_result.py`](../../examples/python/calculix_result.py). Other examples:
[`heat_bracket.py`](../../examples/python/heat_bracket.py), and with air
[`heat_sink.py`](../../examples/python/heat_sink.py).
