# Static-equilibrium certificates

| `kind` | Claim |
|---|---|
| `"static-equilibrium"` | applied loads and reactions balance (3D, within tolerances) |

A `static-equilibrium` certificate claims that applied loads and support
reactions balance: the form of the global equilibrium check of a 3D frame
load combination. Schema:
[`schemas/static-equilibrium.schema.json`](../../schemas/static-equilibrium.schema.json);
authoritative definitions: `Englib/Mechanical/Statics/Wrench.lean`,
`Englib/Cert/Mechanical/Statics/Equilibrium.lean`.

| Field | Type | Meaning |
|---|---|---|
| `applied`, `reactions` | lists of `{point, force, moment}` (3 rationals each; `moment` defaults to 0) | wrenches: nodal loads, resultants of member loads (at the load centroid), support reactions |
| `forceTolerance`, `momentTolerance` | rationals | bounds on each component of `Σ F` and of `Σ (p × F + M)` about the origin |

**What it proves** (`VerifiedEquilibrium.abs_momentAbout_le`): the moment
about **any** point `A` is within `τ_M + (|A₀| + |A₁| + |A₂|) τ_F` per axis;
with zero tolerances, it vanishes about every point. Floating-point solver
results enter through exact conversion, with the residual as tolerance
(`static_equilibrium_certificate`).

**Limits.** Rigid-body statics only: no check of the internal forces, the
deformations, or the load model.

**Error messages**: shape errors; `force balance fails along X: |ΣF| = … > …`,
`moment balance about the origin fails about Y: |ΣM| = … > …`.

**Inputs refused**: no load and no reaction at all.
