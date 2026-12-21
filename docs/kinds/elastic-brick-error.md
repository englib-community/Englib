# Elastic-brick-error certificates

| `kind` | Claim |
|---|---|
| `"elastic-brick-error"` | the energy of the error of an approximate displacement of a 3D elastic solid made of bricks is at most `tol²` |

An `elastic-brick-error` certificate is the 3D form of `elastic-tri-error`: a solid with small
displacements and a linear material, made of bricks of a grid as in `brick-error`. It bounds the
error of a finite element displacement in energy (the constitutive relation error, Ladevèze and
Leguillon, SIAM J. Numer. Anal. 20, 1983; the argument of Prager and Synge, 1947).

**Notation.** Voigt's: the strain is `ε = (ε_xx, ε_yy, ε_zz, γ_yz, γ_xz, γ_xy)` with
`γ_yz = ∂u_y/∂z + ∂u_z/∂y` and so on, the stress `σ = (σ_xx, σ_yy, σ_zz, σ_yz, σ_xz, σ_xy)`, and
the material law `σ = C ε`, with `C` a symmetric positive definite 6 × 6 matrix. Units are the
user's, as long as they agree.

**The solid.** Grid planes `x`, `y`, `z` (increasing) and the list `bricks` of grid indices
`[i, j, k]`, for the brick `[x_i, x_{i+1}] × [y_j, y_{j+1}] × [z_k, z_{k+1}]`; each brick is
listed once, and is named by its position in the list. Two bricks of the list that touch along a
face share it.

**Faces on the boundary.** Each is listed once in `faces` as
`{"brick": n, "face": "xMin" | "xMax" | "yMin" | "yMax" | "zMin" | "zMax", ...}` with:
- `fix`: letters among `x`, `y`, `z`, the parts of the displacement held there (`u = g`, with
  `g = [gx, gy, gz]` three polynomials, 0 if left out); a roller on a face `zMin` is `"z"`;
- `t = [tx, ty, tz]`: the traction (force per unit of area, polynomials, 0 if left out) on the
  parts not fixed. A pressure `p` on a face `zMax` is `t = [[], [], -p]`.

A free face has neither; it must still be listed. A face on the boundary left out of `faces` is
refused, and so is a shared face listed there.

**Materials and loads.** `C` is the same everywhere, or one per brick in `CCells`. The load per
unit of volume `b = [bx, by, bz]` (0 if left out), or one per brick in `bCells`.

**The displacement and the stress.** For each brick, polynomials in `x`, `y`, `z` (written as
in `brick-error`): the finite element displacement `u[n] = [ux, uy, uz]` and a balanced stress
`s[n] = [sxx, syy, szz, syz, sxz, sxy]`. Schema:
[`schemas/elastic-brick-error.schema.json`](../../schemas/elastic-brick-error.schema.json);
definitions: `Englib/Core/FiniteElement/ElasBrick/Defs.lean`,
`Englib/Core/FiniteElement/ElasBrick.lean`,
`Englib/Cert/Core/FiniteElement/ElasticBrickError.lean`.

**What the checker tests**, exactly, with fractions:
- `C` is symmetric and positive definite: its inverse `S` is checked (`S C = I`), and so is its
  factorisation `S = L D Lᵀ` with every pivot at least 0;
- in each brick, `Σ_j ∂σ_ij/∂x_j + b_i = 0` for `i = x, y, z`;
- on each shared face, the displacement is the same seen from both bricks, and so is the
  traction;
- on each face on the boundary, each fixed part of the displacement equals `g`, and each part of
  the traction not fixed equals `t`;
- `η² = Σ ∫ (σ − C ε(u_h)) · S (σ − C ε(u_h)) ≤ tol²` (integrals over bricks computed exactly,
  each brick's share rounded up).

**What it proves**: for every true displacement `u`, the energy of the error
`Σ ∫ ε(u − u_h) · C ε(u − u_h)` is at most `tol²`
(`Englib.ElasBrick.Sol.energy_le`, `Cert.VerifiedElasticBrick.energy_le`). "True displacement"
has its weak meaning: `u` is continuous on each closed brick and smooth inside it, its strains
have finite energy, it equals `g` on the fixed parts, and it satisfies the principle of virtual
work for every such displacement that is 0 on the fixed parts. Its strains may jump between
materials and grow without limit near edges and corners.

**Not proved**: that the model is right for the part (small displacements, a linear material,
the loads and supports), that the bricks match the drawing, that a true displacement exists, or
anything about the stress or displacement at a point. It says nothing about the strength or
safety of a part. The checker lists these under "evidence still needed".

**Producer.** `elastic_brick_fem` (trilinear bricks, floats) and
`elastic_brick_error_certificate` in `python/englib_cert/elastic_brick.py`; `elastic_isotropic`
gives `C` for an isotropic material, `elastic_brick_faces` lists the faces on the boundary. The
balanced stress comes from three Maxwell stress functions, each a tricubic Hermite polynomial on
each brick, continuous with its slope across faces: such a stress balances no load and has
continuous tractions, whatever its numbers, so they can be rounded to fractions. The loads on the
boundary fix some of them exactly; the rest are fitted by least squares to the finite element
stress. A load `b` adds `σ_xx = −∫ b_x dx`, `σ_yy = −∫ b_y dy`, `σ_zz = −∫ b_z dz`. Limits of
this producer (not of the checker): `b` the same polynomial everywhere, of degree at most 2;
tractions of degree at most 2; `g` linear; and where two loaded faces meet, the loads must allow
one stress there.

**Cost.** The native checker takes about 1.5 s for 32 bricks and 12 s for 256 (each brick's
polynomials have up to 64 terms per part).
