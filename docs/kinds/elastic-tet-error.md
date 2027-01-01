# Elastic-tet-error certificates

| `kind` | Claim |
|---|---|
| `"elastic-tet-error"` | the energy of the error of a finite element solution of 3D elasticity on tetrahedra is at most `tol²` |

An `elastic-tet-error` certificate is like `tet-error`, but for the displacement and the stress of a
loaded part. The model is 3D linear elasticity with small displacements: `σ = C ε(u) − l` and
`div σ + b = 0`, in a solid made of tetrahedra. Stress and strain are in Voigt's notation, in the
order `xx, yy, zz, yz, xz, xy`, with the shear strains `γ = 2 ε`.

**The mesh.** `nodes`, `tetrahedra` and the faces are as in [`tet-error`](tet-error.md): face `i` of
a tetrahedron is the one opposite its corner `i`, and two tetrahedra that share a face must both
have its three corners.

**Materials and loads.**
- `materials`: a list of stiffnesses `C`, each six rows of six. `material` gives the one of each
  tetrahedron (the first if left out);
- `b`: a force per unit of volume (`bCells`: one per tetrahedron); 0 if left out;
- `prestress`: six numbers `l` per tetrahedron; 0 if left out. For a part heated by `T`,
  `l = C α T`, with `α` the thermal expansion `(α, α, α, 0, 0, 0)`.

**The surface.** Every face that no other tetrahedron shares is on the surface, and must be listed:
- `fixed`: groups of faces, each with its `parts`, letters among `x`, `y`, `z`. These parts of the
  displacement equal `value` (three numbers, 0 if left out), plus `slope · (x, y, z)` if `slope`
  (three rows of three) is given. A symmetry plane fixes one part only;
- `forces`: for each face, the whole force on it, three numbers, spread evenly over the face. A
  face may be in `fixed` and in `forces`, if the force is along parts that are not fixed;
- `free`: no force and nothing fixed.

A face in none of them is refused.

**The solution and the stress.** `u` holds three numbers per node: the displacement found by a
finite element program with linear elements. `stress` holds a balanced stress `σ̂ ≈ C ε(u_h) − l`,
plus `l`: six numbers at each of the four corners of each tetrahedron, linear in between. The stress
may jump from one tetrahedron to the next, but not its traction. Schema:
[`schemas/elastic-tet-error.schema.json`](../../schemas/elastic-tet-error.schema.json); definitions:
`Englib/Core/FiniteElement/ElasTet.lean`, `Englib/Cert/Core/FiniteElement/ElasticTetError.lean`.

**What the checker tests**, exactly, with fractions:
- each stiffness is symmetric and positive definite (its inverse is checked, with an `L D Lᵀ`
  factorisation), and each signed volume is above 0;
- in each tetrahedron, `div (σ̂ − l) + b = 0`;
- on each shared face, the displacement is the same seen from both sides, and so is the traction of
  `σ̂ − l`;
- on the surface, each part of the displacement is the fixed one, or the traction carries exactly
  the given force (0 on a free face);
- `η² = Σ ∫ (σ̂ − C ε(u_h)) · C⁻¹ (σ̂ − C ε(u_h)) ≤ tol²`.

**What it proves**: for every true displacement `u` of the model, the energy of the error
`Σ ∫ ε(u − u_h) · C ε(u − u_h)` is at most `tol²` (the Prager–Synge bound,
`Cert.VerifiedElasticTet.energy_le`). "True displacement" has its usual meaning: continuous on each
tetrahedron and across the faces, with strains of finite energy, equal to the given values where it
is fixed, and obeying the principle of virtual work. Its stress may grow without limit at a sharp
inner corner. This is not a bound on the stress at each point.

As for `tet-error`, the checker also proves that no two tetrahedra overlap and that there is no
hidden crack. It does not prove that the mesh matches the drawing of the part.

**A quantity of interest** (optional `goal`): how far a loaded face moves on average, or the average
stress in a small volume. Such a number is
`Σ ∫ (volumeWeight · u + strainWeight · ε(u) + stressWeight · σ)`, plus each `faceWeight` times the
average of `u` on its face. `goal` gives the weights (each optional, one row per tetrahedron or per
face), the solution of the *dual* problem, whose load is the weights and which is 0 where the
displacement is fixed (`z`, `stress`, `tol`), and the claimed range `[lo, hi]`. **What it proves:**
for every true displacement and every solution of the dual problem, the number lies in `[lo, hi]`
(`Englib/Core/FiniteElement/ElasTetGoal.lean`, `Cert.VerifiedElasticTetGoal.within`). It does not
prove that the dual problem has a solution. It is an average, never the largest stress.

**Not covered yet**: contact, large displacements, plastic materials, forces that vary inside a
face, loads that vary inside a tetrahedron, and elements other than linear ones. Linear tetrahedra
are stiff in bending, so the proved range of a thin part stays wide until the mesh is fine.

The Python producer: `elastic_tet_fem` gives a linear finite element solution,
`elastic_tet_error_certificate` builds the certificate from node displacements (its own, or those of
another solver), and `elastic_tet_goal` adds a quantity of interest. `elastic_tet_spread` shares a
total force, or an average, out over several faces; `elastic_isotropic` gives `C` from Young's
modulus and Poisson's ratio; `tet_grid` and `inp_tetrahedra` give meshes, and `read_frd` and `frd_values` the displacements of a
CalculiX result file (`.frd`). The balanced stress needs
numpy and scipy. It is the closest one of its kind (the element of Johnson and Mercier, on each
tetrahedron cut into four), so the certificate holds four times the solver's tetrahedra. Example:
[`loaded_bracket.py`](../../examples/python/loaded_bracket.py).
