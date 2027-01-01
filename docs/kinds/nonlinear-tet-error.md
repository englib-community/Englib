# Nonlinear-tet-error certificates

| `kind` | Claim |
|---|---|
| `"nonlinear-tet-error"` | the error of a finite element solution in a solid whose conductivity depends on the temperature is at most `tol²`, and an average temperature lies in `[lo, hi]` |

A `nonlinear-tet-error` certificate is like [`tet-error`](tet-error.md), but the conductivity depends
on the solution. The model, in a solid made of tetrahedra, is `−div (k(u) ∇u) + c u = f`. The usual
example is steady heat in a part with a large range of temperatures: `u` is the temperature and `k`
the conductivity. Steel at 600 °C conducts about a third less than at 20 °C, and many ceramics lose
more.

**The materials.** Each one of `materials` is a list of points `[u, k]` with growing `u` and `k > 0`:
straight lines in between, constant before the first point and after the last one. `material` is the
index of the material of each tetrahedron.

**The mesh, the surface and the load** are as in `tet-error`: `nodes`, `tetrahedra`, `fixed`,
`inflow`, `insulated`, `exchange`, `f` or `fCells`, and `c` or `cCells`. `u` holds the solution
(linear elements), one value per node. Schema:
[`schemas/nonlinear-tet-error.schema.json`](../../schemas/nonlinear-tet-error.schema.json);
definitions: `Englib/Core/FiniteElement/TetLaw.lean`, `Englib/Core/FiniteElement/TetLawGoal.lean`,
`Englib/Cert/Core/FiniteElement/NonlinearTetError.lean`.

**What makes the proof work.** `flow` holds, per tetrahedron, how much of a balanced heat flux goes
out through each face, as in `tet-error`. A change of the temperature also changes the conductivity,
and this could make a small error grow. `second` holds the flows of a second balanced field, which
proves that it does not: it pays for that change everywhere. `kept` is the part of the smallest
conductivity of each material in which the error is measured; the rest is used up by the change.
The more the conductivity changes over the part, the smaller `kept` must be.

**What the checker tests**, exactly, with fractions:
- each material has growing `u` and `k > 0`; the checker finds its smallest value and its largest
  slope itself;
- the tetrahedra do not overlap and fit face to face; `u` has the fixed values;
- the flows balance the load in each tetrahedron, are the same on both sides of a shared face, and
  are the given ones on the surface;
- the second field is balanced, carries nothing through faces with a given inflow, at most a quarter
  of `value` through each face in `exchange`, and is large enough at every corner;
- the distance of the balanced flux from the flux of `u_h`, squared and divided by
  `m = kept` · (smallest conductivity), plus what the bends of the curves cost, is at most `tol²`.

**What it proves**, for every solution `u` of the model in the usual weak sense:
`Σ ∫ (m |∇u − ∇u_h|² + c (u − u_h)²) ≤ tol²`; each face in `exchange` adds half of its `value` times
the average of `(u − u_h)²` on the left (`Cert.VerifiedNonlinearTet.size_le`). It does not prove that
the model has a solution.

**A quantity of interest** (optional `goal`): `Q(u) = Σ ∫ weight · u`, plus each `faceWeight` times
the average of `u` on its face. `z` and `flow` solve a second, linear problem, whose load is the
quantity, and `tol` is its bound. `turn` holds, per tetrahedron, about the slope of the curve times
`∇u_h · ∇z_h`; `share` holds two numbers that share out the products of two errors. Any numbers that
pass are fine, good ones make the range narrow. **What it proves:** `Q(u)` lies in `[lo, hi]` for
every solution `u` of the model (`Cert.VerifiedNonlinearTetGoal.within`). Nothing is assumed about
the second problem. The width shrinks with the square of the size of the tetrahedra; a little slower
where the temperature crosses a sharp bend of a curve, so a curve with many points close together
gives a narrower range than one with a few sharp bends.

**Not covered yet**: heat lost by radiation, a film coefficient that depends on the temperature, a
conductivity that depends on the direction, and heat over time with such a material. When the
conductivity changes very much over the part (by more than about a factor of three), the producer
may find no proof. The bound is not a bound at each point.

The Python producer: `tet_law_fem` solves the model; `tet_law_certificate` builds the certificate
from the node values of any solver with linear elements; `tet_law_goal` adds a quantity of interest.
The node values may come from CalculiX (`inp_tetrahedra`, `read_frd`, `frd_values`): its
`*CONDUCTIVITY` table means the same curve, straight lines between the points and constant outside.
Example: [`hot_support.py`](../../examples/python/hot_support.py).
