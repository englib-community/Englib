/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FiniteElement.ElasticTetError
public import Englib.Core.FiniteElement.ElasTetGoal
public import Englib.Core.FiniteElement.TetCover

/-!
# ElasticTetError: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedElasticTet.energy_le`.
* `Cert.VerifiedElasticTet.integral_union`.
* `Cert.VerifiedElasticTetGoal.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert MeasureTheory

namespace Englib.Cert

/-- The checks of the mesh, in the model's words. -/
theorem VerifiedElasticTet.ok' (V : VerifiedElasticTet) : V.M.ok = true := V.M.okPar_eq ▸ V.ok

/-- The bound, in the model's words: `η² ≤ tol²`. -/
theorem VerifiedElasticTet.bound' (V : VerifiedElasticTet) : V.M.eta2 ≤ V.tol ^ 2 :=
  V.M.eta2_le_eta2Par.trans V.bound

/-- **The energy of the error is at most `tol²`**: for every true displacement `u` of the model
(`ElasTet.Sol`: continuous on each tetrahedron, with strains of finite energy, `u = g` where fixed,
and the principle of virtual work), `Σ ∫ ε(u − u_h) · C ε(u − u_h) ≤ tol²` over the tetrahedra. -/
theorem VerifiedElasticTet.energy_le (V : VerifiedElasticTet) (S : ElasTet.Sol V.M) :
    S.energy ≤ (V.tol : ℝ) ^ 2 :=
  (S.energy_le V.ok').trans (by exact_mod_cast V.bound')

/-- **The tetrahedra do not overlap**: two of them meet on a set of zero volume, so a sum of
integrals over the tetrahedra is the integral over the solid they make up. -/
theorem VerifiedElasticTet.integral_union (V : VerifiedElasticTet) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ∀ k < V.M.n, IntegrableOn f (V.M.T k)) :
    ∫ z in V.M.shape.region, f z = ∑ k ∈ Finset.range V.M.n, ∫ z in V.M.T k, f z :=
  V.M.shape.integral_union (V.M.shape.sepOk_of_coverOk V.cover) hf

/-- **No hidden crack**: no two faces on the surface of different tetrahedra lie on each other. -/
theorem VerifiedElasticTet.crack (V : VerifiedElasticTet) : V.M.shape.crackOk = true :=
  V.M.shape.crackOk_of_coverOk V.cover

/-- The shift of a quantity of interest is `−Σ ∫ stressWeight · l`. -/
theorem VerifiedElasticTet.shift_eq (V : VerifiedElasticTet) (ws : ℕ → ℕ → HyperTet.Poly) :
    (elasTetShift V.M ws : ℝ) = -∑ k ∈ Finset.range V.M.n, ∫ z in V.M.T k,
      ∑ i ∈ Finset.range 6, Poly3.ev (ws k i) z * Poly3.ev (V.M.l k i) z := by
  rw [elasTetShift, Par.sum_range]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun k hk =>
    V.M.dotOn_eq (V.M.facts V.ok' (Finset.mem_range.1 hk)) 6 _ _

/-- **The quantity of interest lies in `[lo, hi]`**: for every true displacement `u` of the model
and every solution `z` of the dual problem (both of the kind `ElasTet.Sol`),
`lo ≤ Q(u) − Σ ∫ stressWeight · l ≤ hi`, with `Q(u) = Σ ∫ (wb · u + wl · ε(u))` plus each
`faceWeight` times the average of `u` on its face. The checker sets `wl` to
`strainWeight + C stressWeight`, so the number in the middle is
`Σ ∫ (volumeWeight · u + strainWeight · ε(u) + stressWeight · (C ε(u) − l))` plus the averages over
faces (`C` is symmetric: `ElasTet.work_symm`). -/
theorem VerifiedElasticTetGoal.within (G : VerifiedElasticTetGoal) (S : ElasTet.Sol G.V.M)
    (Z : ElasTet.Sol (G.V.M.withDual G.wb G.wl G.wt G.zh G.ds)) :
    (G.lo : ℝ) ≤ S.goal (G.V.M.withDual G.wb G.wl G.wt G.zh G.ds) + elasTetShift G.V.M G.ws ∧
      S.goal (G.V.M.withDual G.wb G.wl G.wt G.zh G.ds) + elasTetShift G.V.M G.ws ≤ G.hi := by
  set D := G.V.M.withDual G.wb G.wl G.wt G.zh G.ds
  have okD : D.ok = true := D.okPar_eq ▸ G.okD
  have boundD : D.eta2 ≤ G.tolD ^ 2 := D.eta2_le_eta2Par.trans G.boundD
  have hr := G.range
  have h := S.goal_near G.V.ok' okD Z G.tol_pos G.tolD_pos G.V.bound' boundD
  have d := G.V.M.goalDownPar_le D
  have u := G.V.M.le_goalUpPar D
  have r1 : (G.lo : ℝ) ≤ (G.V.M.goalEst D : ℝ) + elasTetShift G.V.M G.ws -
      (G.V.tol : ℝ) * G.tolD := by
    have : G.lo ≤ G.V.M.goalEst D + elasTetShift G.V.M G.ws - G.V.tol * G.tolD := by
      linarith [hr.1]
    exact_mod_cast this
  have r2 : (G.V.M.goalEst D : ℝ) + elasTetShift G.V.M G.ws + (G.V.tol : ℝ) * G.tolD ≤ G.hi := by
    have : G.V.M.goalEst D + elasTetShift G.V.M G.ws + G.V.tol * G.tolD ≤ G.hi := by
      linarith [hr.2]
    exact_mod_cast this
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

end Englib.Cert
