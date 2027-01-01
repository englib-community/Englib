# Nonlinear-tri-error certificates

| `kind` | Claim |
|---|---|
| `"nonlinear-tri-error"` | the error of a finite element solution with a material that saturates is at most `tol²`, and the energy of the field lies in `[lo, hi]` |

A `nonlinear-tri-error` certificate is like [`tri-error`](tri-error.md), but the coefficient of the
material depends on the slope of the solution. The model, on a region made of triangles, is
`−div (ν(|∇u|²) ∇u − F) = f`.

**The usual example is a magnetic field** in the cross-section of a long machine: a motor, a
transformer, an electromagnet. `u` is the magnetic potential along the axis, in Wb/m. `|∇u|` is the
flux density `B`, in T. `ν` is the reluctivity, `H / B`: it grows many times when steel saturates.
`f` is the current density, in A/m², and `F` stands for the magnets (`H` needed to cancel them). On a
`fixed` side with a constant value no flux crosses; on an `insulated` side the flux crosses at a
right angle, as in a plane of symmetry.

**The materials.** Each one of `materials` gives `ν` as a function of `s = |∇u|²` (for a magnet
field, `B²`): `start` at `s = 0`, then `knots`, a list of points `[s, ν]`. Between two points `ν` is
linear in `s`, and after the last one it is constant. So `ν` is an exact fraction wherever the
computed slope is one. Air has no knots. `material` is the index of the material of each triangle.

**The mesh and the loads.** `nodes`, `triangles`, `fixed`, `insulated` and `g` are as in `tri-error`.
`f` is the same everywhere, or is given per triangle in `fCells`; `loads` gives `F` as `[Fx, Fy]` per
triangle. `u` holds the solution (linear elements), one value per node. `flow` holds, per triangle,
how much of a balanced flux goes out through each side; side `i` goes from corner `i` to the next.
Schema: [`schemas/nonlinear-tri-error.schema.json`](../../schemas/nonlinear-tri-error.schema.json);
definitions: `Englib/Core/FiniteElement/SecantLaw.lean`, `Englib/Core/FiniteElement/TriLaw.lean`,
`Englib/Cert/Core/FiniteElement/NonlinearTriError.lean`.

**What the checker tests**, exactly, with fractions:
- each material has a flux that never falls for a growing slope;
- the triangles do not overlap and fit side to side; `u` has the fixed values;
- the flows balance the load in each triangle, are the same on both sides of a shared side, and are
  0 across insulated sides;
- on each triangle, a number `m` such that the flux of the material changes at least `m` times as
  fast as the slope, seen from the computed slope `q`, whatever the true slope `p` is:
  `(ν(|p|²) p − ν(|q|²) q) · (p − q) ≥ m |p − q|²`. The checker finds `m` itself. It is larger where
  the steel is saturated, which makes the bound sharper there;
- `η² = Σ ∫ |σ − ν(|q|²) q|² / m ≤ tol²`, with `σ` the balanced flux plus `F`.

**What it proves**, for every solution `u` of the model in the usual weak sense:
- **the error**: `Σ ∫ m |∇u − ∇u_h|² ≤ tol²` (`Cert.VerifiedNonlinearTri.error_le`);
- **the energy** (optional `energy`): `J(u) = Σ ∫ (W(|∇u|²) − F · ∇u − f u)` lies in `[lo, hi]`, with
  `W(s) = ½ ∫₀ˢ ν` the energy per volume (`Cert.VerifiedNonlinearTri.energy_within`).

**What the energy says.** For a magnetic field with `u = 0` on the fixed sides, `−J` is the co-energy
per meter of machine. Its change with the current of a coil is the flux linked by the coil, and its
change with the position of a part is the force on it. The range shrinks with the square of the
error: with triangles half as large, it is about a fourth, or about half near sharp corners.

**Not covered yet**: hysteresis, eddy currents, steel that is not the same in all directions, sides
that repeat (one pole of a motor), and a solid in three dimensions. The bound is not a bound at each
point.

The Python producer: `magnetic_curve` makes a material from measured points `(B, H)`, with more
points where a straight line needs them; `linear_material` is air or copper; `tri_law_fem` solves the
model (Newton's method); `tri_law_certificate` builds the certificate from the node values of any
solver with linear elements. Example:
[`magnetic_core.py`](../../examples/python/magnetic_core.py).
