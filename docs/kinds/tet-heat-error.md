# Tet-heat-error certificates

| `kind` | Claim |
|---|---|
| `"tet-heat-error"` | at every time after 0, the error in stored heat of a computed temperature in a solid made of tetrahedra is at most `tol²` |

A `tet-heat-error` certificate is like [`tet-error`](tet-error.md), but the temperature changes with
time. The model is `m ∂u/∂t − div (a ∇u) + c u = f`: a part that warms up, cools down or is
quenched. `m` is the heat needed to warm a unit of volume by one degree (density times specific
heat), and `u` is the temperature.

**The mesh, the materials and the surface** are as in `tet-error`: `nodes`, `tetrahedra`, `a`, `c`,
`f`, `fixed`, `inflow`, `insulated`, `exchange`. `m` is the same everywhere, or is given tetrahedron
by tetrahedron in `mCells`. They do not change with time, except for one thing: `factor`, one number
per time, multiplies `f` and `inflow`, with straight lines in between. With it a heater can be
switched on, or a load can follow a curve.

**Time.** `times` starts at 0 and grows. `u` has one list of node values per time; between two times
`u_h` is on a straight line. The true state at time 0 is `initial` everywhere, or `initialNodes`
(one value per node). It may jump at the surface: a part at 20 °C whose face is held at 100 °C from
time 0 on. `u_h` has the fixed values from time 0 on, so it differs from the true state there; that
difference counts in the bound.

**The flux.** For each step and tetrahedron, `flow` holds how much of a balanced flux `σ` goes out
through each face at the start of the step, and `flowEnd` the same at its end (the same numbers if
left out). In between, `σ` is on a straight line too. Schema:
[`schemas/tet-heat-error.schema.json`](../../schemas/tet-heat-error.schema.json); definitions:
`Englib/Core/FiniteElement/TetTime.lean`, `Englib/Cert/Core/FiniteElement/TetHeatError.lean`.

**What the checker tests**, exactly, with fractions:
- the times grow, `m > 0`, and the mesh passes the checks of `tet-error` (no overlap, no hidden
  crack);
- at both ends of each step, `σ` passes the checks of `tet-error` with the heat being stored taken
  from the load: `div σ = c uh − f + m ∂uh/∂t` in each tetrahedron, the same flow on both sides of
  a shared face, the given inflows, the fixed values;
- the error at time 0, `Σ ∫ m (initial − uh)²`, plus the integral over all steps of the static bound
  `η²(t)`, is at most `tol²`. During a step `η²` is a polynomial of degree 2 in time, so its integral
  is exact.

**What it proves**: for every solution `u` of the model, at **every** time `t` after 0 up to the last
one, listed or not, `Σ ∫ m (u − u_h)² ≤ tol²` (`Cert.VerifiedTetHeat.err_le`). "Solution" has its
usual meaning for this kind of equation: it solves the model in the weak sense at each time inside a
step, is continuous in time and space after time 0, has a rate of change inside each step, and
starts from the given state in the mean square. This is not a bound at each point.

**Quantities of interest** (optional `goals`). Each one is a weighted integral `Σ ∫ weight · u`, with
one number per tetrahedron: with `1 / volume` on some tetrahedra and 0 elsewhere, it is their average
temperature. `first` and `last` are indices into `times`, and `[lo, hi]` is the claimed range. **What
it proves:** at every time from `times[first]` to `times[last]` the quantity lies in `[lo, hi]`
(`Cert.VerifiedTetHeatGoal.within`). So one certificate can say that an average temperature stays
below a limit during the whole process. The bound used at each time is the one reached by the end of
that step, not `tol`.

**How good is the bound?** It adds up over the steps and never shrinks, so after a long time it is
wider than the true error. It follows the length of the steps: half the step gives about half the
bound, until the size of the tetrahedra decides. After a sudden change, use short steps first.

**Not covered yet**: fixed values or a temperature of the air that change with time, materials that
depend on the temperature, melting, radiation, and averages over a face.

The Python producer: `tet_heat_fem` steps through time with linear finite elements,
`tet_heat_certificate` builds the certificate from the node values at each time (its own, or those of
another solver) with its `goals`, `tet_average` gives the weights of an average, and `heat_times`
gives steps that grow. Example: [`heat_sink_warmup.py`](../../examples/python/heat_sink_warmup.py).
