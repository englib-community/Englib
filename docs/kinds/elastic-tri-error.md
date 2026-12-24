# Elastic-tri-error certificates

| `kind` | Claim |
|---|---|
| `"elastic-tri-error"` | the energy of the error of an approximate displacement of a plane elastic body on a mesh of triangles is at most `tol²` |

An `elastic-tri-error` certificate is like `tri-error`, but for plane elasticity: a flat body in
plane stress or plane strain, with small displacements and a linear material. It bounds the error
of a finite element displacement in energy, the quantity a structural analyst calls the
constitutive relation error; the argument is that of the Prager–Synge bound.

**Notation.** Voigt's: the strain is `ε = (ε_xx, ε_yy, γ_xy)` with `γ_xy = ∂u_x/∂y + ∂u_y/∂x`,
the stress `σ = (σ_xx, σ_yy, σ_xy)`, and the material law `σ = C ε`, with `C` a symmetric
positive definite 3 × 3 matrix. For plane stress `C` may include the thickness; then the energy
is that of the plate, else it is per unit of thickness. Units are the user's, as long as they
agree.

**The mesh** is as in `tri-error`: `nodes` `[x, y]`, `triangles` of three node indices,
counterclockwise, side `i` from corner `i` to corner `i + 1`. Two triangles that share a side
both have its two corners, in opposite order.

**Sides on the edge.** Each is listed once in `edges` as `{"side": [triangle, side], ...}` with:
- `fix`: `"x"`, `"y"` or `"xy"`, the parts of the displacement held there (`u = g`, with
  `g = [gx, gy]` two polynomials, 0 if left out); a roller is `"x"` or `"y"`;
- `pressure` `p` and `shear` `s` (polynomials, 0 if left out), acting on the parts not fixed.
  The load per unit of length is `−p n + s t`, with `n` the unit normal pointing out of the body
  and `t` the unit tangent along the side, from its corner `i` to corner `i + 1` (so a positive
  `s` pulls counterclockwise around the body).

A side on the edge with nothing fixed and no load is free; it must still be listed. A side on
the edge left out of `edges` is refused.

**Materials and loads.** `C` is the same everywhere, or one per triangle in `CCells`. The load per
unit of area `b = [bx, by]` (0 if left out), or one per triangle in `bCells`.

**The displacement and the stress.** For each triangle, polynomials in `x` and `y`: the finite
element displacement `ux[k]`, `uy[k]` and a balanced stress `sxx[k]`, `syy[k]`, `sxy[k]`
(rows over powers of `x`, as in `tri-error`). Schema:
[`schemas/elastic-tri-error.schema.json`](../../schemas/elastic-tri-error.schema.json);
definitions: `Englib/Core/FiniteElement/ElasTri/Defs.lean`,
`Englib/Core/FiniteElement/ElasTri.lean`, `Englib/Cert/Core/FiniteElement/ElasticTriError.lean`.

**What the checker tests**, exactly, with fractions:
- each triangle has its corners counterclockwise; `C` is symmetric and positive definite (its
  inverse `S` is checked, `S C = I`, and its three pivots are above 0);
- in each triangle, `∂σ_xx/∂x + ∂σ_xy/∂y + b_x = 0` and `∂σ_xy/∂x + ∂σ_yy/∂y + b_y = 0`;
- on each shared side, the displacement is the same seen from both triangles, and so is the
  traction (the stress times the normal);
- on each side on the edge, each fixed part of the displacement equals `g`, and each part of the
  traction not fixed equals the load;
- `η² = Σ ∫ (σ − C ε(u_h)) · S (σ − C ε(u_h)) ≤ tol²` (integrals over triangles computed exactly);
- no two triangles overlap, and no corner lies inside a side on the edge (as in `tri-error`).

**What it proves**: for every true displacement `u`, the energy of the error
`Σ ∫ ε(u − u_h) · C ε(u − u_h)` is at most `tol²`
(`Englib.ElasTri.Sol.energy_le`, `Cert.VerifiedElasticTri.energy_le`). "True displacement" has
its weak meaning: `u` is continuous on each triangle with strains of finite energy, equals `g`
on the fixed parts, and satisfies the principle of virtual work for every displacement that is 0
on the fixed parts. Its strains may jump between materials and grow without limit near corners.

**Not proved**: that the model is right for the part (plane stress or plane strain, small
displacements, a linear material, the loads and supports), that the triangles match the drawing,
that a true displacement exists, or anything about the stress or displacement at a point. It
says nothing about the strength or safety of a part. The checker lists these under "evidence
still needed".

**Producer.** `elastic_fem` (linear triangles, floats) and `elastic_tri_error_certificate` in
`python/englib_cert/elastic.py`; `elastic_plane_stress` and `elastic_plane_strain` give `C` for
an isotropic material. The balanced stress comes from an Airy stress function, a quintic on each
triangle with its value and slope continuous (Argyris' element): such a stress balances no
load and has continuous tractions, whatever its numbers, so they can be rounded to fractions.
The loads on the edge fix some of them exactly; the rest are
fitted by least squares to the finite element stress. A load `b` adds `σ_xx = −∫ b_x dx`,
`σ_yy = −∫ b_y dy`. Limits of this producer (not of the checker): `b` the same polynomial
everywhere, of degree at most 2; loads of degree at most 3; `g` linear; and at a corner where two
loaded sides meet, the loads must allow one stress there.

**A lower bound** (optional `lower`). The energy bound above is an upper bound. `lower` gives a
test displacement `w` (`wx`, `wy`, one polynomial per triangle each), the same on both sides of
every shared side and 0 in each fixed direction, and a claimed `lo`. The checker computes
exactly `r = Σ ∫ (b · w − C ε(u_h) · ε(w))` plus the work of the loads on the edge on `w`, and
`N = Σ ∫ ε(w) · C ε(w)`, and checks `r > 0` and `lo² N ≤ r²`. **What it proves:** for every
true displacement `u`, the energy of the error is at least `lo²`
(`Englib/Core/FiniteElement/ElasTriLower.lean`, `Cert.VerifiedElasticLower.energy_ge`): the
principle of virtual work gives `Σ ∫ ε(u − u_h) · C ε(w) = r`, and the Cauchy–Schwarz
inequality for the material (`C` symmetric and positive definite, as checked) gives
`r² ≤ E · N`. The Python producer `elastic_tri_lower` takes the correction found with
quadratic bubbles on the sides and cubic bubbles in the triangles, for each part of the
displacement.

**The effectivity of a stress error estimate** (optional `recovered`, needs `lower`).
Structural programs report a Zienkiewicz–Zhu estimate: a smoothed ("recovered") stress `σ*`,
continuous across the triangles, and `η*² = Σ ∫ (σ* − C ε(u_h)) · S (σ* − C ε(u_h))` with `S`
the compliance. It is an estimate, not a bound. `recovered` gives `σ*` (`sxx`, `syy`, `sxy`, one
polynomial per triangle each; any field is accepted) and a claimed range `effectivity: [lo, hi]`
for the effectivity index `η* / √E`. The checker computes `η*²` exactly and checks
`lo · tol ≤ η*` and `η* ≤ hi · lower.lo`. **What it proves:** for every true displacement,
`lo² E ≤ η*² ≤ hi² E` (`Cert.VerifiedElasticRec.effectivity`). The Python producer
`elastic_tri_recovered` builds `σ*` by superconvergent patch recovery (`method="spr"`) or by an
average weighted by area (`"average"`). Example: `examples/python/elastic_zz_effectivity.py`
(a cantilever plate on two meshes).
