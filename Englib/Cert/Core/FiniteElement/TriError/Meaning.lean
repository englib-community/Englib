/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FiniteElement.TriError
public import Englib.Core.FiniteElement.TriGoal
public import Englib.Core.FiniteElement.TriCover

/-!
# TriError: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTriError.energy_le`.
* `Cert.VerifiedTriError.integral_union`.
* `Cert.VerifiedTriGoal.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert MeasureTheory

namespace Englib.Cert

/-- The checks of the mesh, in the model's words. -/
theorem VerifiedTriError.ok' (V : VerifiedTriError) : V.M.ok = true := V.M.okPar_eq ▸ V.ok

/-- The bound, in the model's words: `η² ≤ tol²`. -/
theorem VerifiedTriError.bound' (V : VerifiedTriError) : V.M.eta2 ≤ V.tol ^ 2 :=
  V.M.eta2_le_eta2Up.trans (V.M.eta2Par_eq ▸ V.bound)

/-- No two triangles overlap, in the model's words. -/
theorem VerifiedTriError.sep' (V : VerifiedTriError) : V.M.sepOk = true :=
  V.M.sepOk_of_sepFast (V.M.sepFastQ_eq ▸ V.sep)

/-- No corner lies inside a side on the edge, in the model's words. -/
theorem VerifiedTriError.hang' (V : VerifiedTriError) : V.M.hangOk = true :=
  V.M.hangOk_of_hangFast V.hang

/-- **The energy of the error is at most `tol²`**: for every solution `u` of the model
(`HyperTri.Sol`: continuous on each triangle, with a slope of finite energy, `u = g` on the fixed
sides, and the model holding in the weak sense),
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ tol²` over the triangles. -/
theorem VerifiedTriError.energy_le (V : VerifiedTriError) (S : HyperTri.Sol V.M) :
    S.energy ≤ (V.tol : ℝ) ^ 2 :=
  (S.energy_le V.ok').trans (by exact_mod_cast V.bound')

/-- **The triangles do not overlap**: two of them meet on a set of zero area, so a sum of
integrals over the triangles is the integral over the region they make up. -/
theorem VerifiedTriError.integral_union (V : VerifiedTriError) {f : ℝ × ℝ → ℝ}
    (hf : ∀ k < V.M.n, IntegrableOn f (V.M.T k)) :
    ∫ z in V.M.region, f z = ∑ k ∈ Finset.range V.M.n, ∫ z in V.M.T k, f z :=
  V.M.integral_union V.sep' hf

/-- **The quantity of interest lies in `[lo, hi]`**: for every solution `u` of the model and
every solution `z` of the dual problem (both of the kind `HyperTri.Sol`),
`lo ≤ Σ ∫ (weight · u + weightX · ∂u/∂x + weightY · ∂u/∂y) ≤ hi`. -/
theorem VerifiedTriGoal.within (G : VerifiedTriGoal) (S : HyperTri.Sol G.V.M)
    (Z : HyperTri.Sol (G.V.M.withDual G.w0 G.wx G.wy G.zh G.dsx G.dsy)) :
    (G.lo : ℝ) ≤ S.goal (G.V.M.withDual G.w0 G.wx G.wy G.zh G.dsx G.dsy) ∧
      S.goal (G.V.M.withDual G.w0 G.wx G.wy G.zh G.dsx G.dsy) ≤ G.hi := by
  set D := G.V.M.withDual G.w0 G.wx G.wy G.zh G.dsx G.dsy
  have okD : D.ok = true := D.okPar_eq ▸ G.okD
  have boundD : D.eta2 ≤ G.tolD ^ 2 := D.eta2_le_eta2Up.trans (D.eta2Par_eq ▸ G.boundD)
  have hr := G.range
  rw [HyperTri.Mesh.goalEstQ_eq] at hr
  have h := S.goal_near G.V.ok' okD Z G.tol_pos G.tolD_pos G.V.bound' boundD
  have r1 : (G.lo : ℝ) ≤ (G.V.M.goalEst (G.V.M.withDual G.w0 G.wx G.wy G.zh G.dsx G.dsy) : ℝ) -
      (G.V.tol : ℝ) * G.tolD := by exact_mod_cast hr.1
  have r2 : (G.V.M.goalEst (G.V.M.withDual G.w0 G.wx G.wy G.zh G.dsx G.dsy) : ℝ) +
      (G.V.tol : ℝ) * G.tolD ≤ G.hi := by exact_mod_cast hr.2
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

end Englib.Cert
