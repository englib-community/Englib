/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FiniteElement.TetError
public import Englib.Core.FiniteElement.TetGoal
public import Englib.Core.FiniteElement.TetCover

/-!
# TetError: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTetError.energy_le`.
* `Cert.VerifiedTetError.integral_union`.
* `Cert.VerifiedTetGoal.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert MeasureTheory

namespace Englib.Cert

/-- The checks of the mesh, in the model's words. -/
theorem VerifiedTetError.ok' (V : VerifiedTetError) : V.M.ok = true := V.M.okPar_eq ▸ V.ok

/-- The bound, in the model's words: `η² ≤ tol²`. -/
theorem VerifiedTetError.bound' (V : VerifiedTetError) : V.M.eta2 ≤ V.tol ^ 2 :=
  V.M.eta2_le_eta2Par.trans V.bound

/-- **The energy of the error is at most `tol²`**: for every solution `u` of the model
(`HyperTet.Sol`: continuous on each tetrahedron, with a slope of finite energy, `u = g` on the
fixed faces, and the model with its inflows holding in the weak sense),
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ tol²` over the tetrahedra; on the left, each face that
exchanges with its surroundings adds its coefficient times the average of `(u − u_h)²` on it. -/
theorem VerifiedTetError.energy_le (V : VerifiedTetError) (S : HyperTet.Sol V.M) :
    S.energy ≤ (V.tol : ℝ) ^ 2 :=
  (S.energy_le V.ok').trans (by exact_mod_cast V.bound')

/-- **The tetrahedra do not overlap**: two of them meet on a set of zero volume, so a sum of
integrals over the tetrahedra is the integral over the solid they make up. -/
theorem VerifiedTetError.integral_union (V : VerifiedTetError) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ∀ k < V.M.n, IntegrableOn f (V.M.T k)) :
    ∫ z in V.M.region, f z = ∑ k ∈ Finset.range V.M.n, ∫ z in V.M.T k, f z :=
  V.M.integral_union (V.M.sepOk_of_coverOk V.cover) hf

/-- **No hidden crack**: no two faces on the surface of different tetrahedra lie on each other. -/
theorem VerifiedTetError.crack (V : VerifiedTetError) : V.M.crackOk = true :=
  V.M.crackOk_of_coverOk V.cover

/-- **The quantity of interest lies in `[lo, hi]`**: for every solution `u` of the model and
every solution `z` of the dual problem (both of the kind `HyperTet.Sol`), `lo ≤ Q(u) ≤ hi`, with
`Q(u) = Σ ∫ (weight · u + weightSlope · ∇u)` plus each `faceWeight` times the average of `u` on its
face. -/
theorem VerifiedTetGoal.within (G : VerifiedTetGoal) (S : HyperTet.Sol G.V.M)
    (Z : HyperTet.Sol (G.V.M.withDual G.w0 G.w G.ws G.zh G.ds)) :
    (G.lo : ℝ) ≤ S.goal (G.V.M.withDual G.w0 G.w G.ws G.zh G.ds) ∧
      S.goal (G.V.M.withDual G.w0 G.w G.ws G.zh G.ds) ≤ G.hi := by
  set D := G.V.M.withDual G.w0 G.w G.ws G.zh G.ds
  have okD : D.ok = true := D.okPar_eq ▸ G.okD
  have boundD : D.eta2 ≤ G.tolD ^ 2 := D.eta2_le_eta2Par.trans G.boundD
  have hr := G.range
  have h := S.goal_near G.V.ok' okD Z G.tol_pos G.tolD_pos G.V.bound' boundD
  have r1 : (G.lo : ℝ) ≤ (G.V.M.goalEst D : ℝ) - (G.V.tol : ℝ) * G.tolD := by
    exact_mod_cast hr.1.trans (sub_le_sub_right (G.V.M.goalDownPar_le D) _)
  have r2 : (G.V.M.goalEst D : ℝ) + (G.V.tol : ℝ) * G.tolD ≤ G.hi := by
    exact_mod_cast (add_le_add_left (G.V.M.le_goalUpPar D) _).trans hr.2
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

end Englib.Cert
