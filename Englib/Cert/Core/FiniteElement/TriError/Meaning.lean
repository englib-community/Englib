/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FiniteElement.TriError
public import Englib.Core.FiniteElement.TriGoal
public import Englib.Core.FiniteElement.TriCover
public import Englib.Core.FiniteElement.TriLower

/-!
# TriError: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTriError.energy_le`.
* `Cert.VerifiedTriError.integral_union`.
* `Cert.VerifiedTriGoal.within`.
* `Cert.VerifiedTriLower.energy_ge`.
* `Cert.VerifiedTriRec.effectivity`.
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
  have hd := G.V.M.goalDownPar_le D
  have hu := G.V.M.le_goalUpPar D
  have h := S.goal_near G.V.ok' okD Z G.tol_pos G.tolD_pos G.V.bound' boundD
  have r1 : (G.lo : ℝ) ≤ (G.V.M.goalEst (G.V.M.withDual G.w0 G.wx G.wy G.zh G.dsx G.dsy) : ℝ) -
      (G.V.tol : ℝ) * G.tolD := by
    exact_mod_cast hr.1.trans (sub_le_sub_right hd _)
  have r2 : (G.V.M.goalEst (G.V.M.withDual G.w0 G.wx G.wy G.zh G.dsx G.dsy) : ℝ) +
      (G.V.tol : ℝ) * G.tolD ≤ G.hi := by
    exact_mod_cast (add_le_add_left hu _).trans hr.2
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- **The energy of the error is at least `lo²`**: for every solution `u` of the model,
`lo² ≤ Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)`. -/
theorem VerifiedTriLower.energy_ge (L : VerifiedTriLower) (S : HyperTri.Sol L.V.M) :
    (L.lo : ℝ) ^ 2 ≤ S.energy := by
  have hr := L.V.M.lowerResPar_le L.w
  have hN := L.V.M.lowerNorm_le L.w
  refine S.lower_le L.V.ok' L.test (lt_of_lt_of_le L.res_pos hr) ?_
  have h0 := L.res_pos
  have h1 : L.lo ^ 2 * L.V.M.lowerNorm L.w ≤ L.lo ^ 2 * L.V.M.lowerNormPar L.w :=
    mul_le_mul_of_nonneg_left hN (sq_nonneg _)
  have h2 : L.V.M.lowerResPar L.w ^ 2 ≤ L.V.M.lowerRes L.w ^ 2 :=
    pow_le_pow_left₀ h0.le hr 2
  exact h1.trans (L.bound.trans h2)

/-- **The effectivity index of the estimate lies in `[tlo, thi]`**: for every solution `u` of the
model, with `E = Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` and the estimate
`η*² = Σ ∫ |σ* − a ∇u_h|² / a` of the recovered flux `σ*`,
`tlo² E ≤ η*² ≤ thi² E`; that is, `tlo ≤ η* / √E ≤ thi` when `E > 0`. -/
theorem VerifiedTriRec.effectivity (R : VerifiedTriRec) (S : HyperTri.Sol R.L.V.M) :
    (R.tlo : ℝ) ^ 2 * S.energy ≤ ((R.L.V.M.withFlux R.rsx R.rsy).eta2 : ℝ) ∧
      ((R.L.V.M.withFlux R.rsx R.rsy).eta2 : ℝ) ≤ (R.thi : ℝ) ^ 2 * S.energy := by
  have hE := R.L.V.energy_le S
  have hL := R.L.energy_ge S
  have hd := R.L.V.M.recDownPar_le R.rsx R.rsy
  have hu : (R.L.V.M.withFlux R.rsx R.rsy).eta2 ≤ (R.L.V.M.withFlux R.rsx R.rsy).eta2Par :=
    (R.L.V.M.withFlux R.rsx R.rsy).eta2Par_eq ▸ (R.L.V.M.withFlux R.rsx R.rsy).eta2_le_eta2Up
  have low : ((R.tlo ^ 2 * R.L.V.tol ^ 2 : ℚ) : ℝ) ≤
      ((R.L.V.M.withFlux R.rsx R.rsy).eta2 : ℝ) := by exact_mod_cast R.low.trans hd
  have high : ((R.L.V.M.withFlux R.rsx R.rsy).eta2 : ℝ) ≤ ((R.thi ^ 2 * R.L.lo ^ 2 : ℚ) : ℝ) := by
    exact_mod_cast hu.trans R.high
  push_cast at low high
  constructor
  · exact (mul_le_mul_of_nonneg_left hE (sq_nonneg _)).trans low
  · exact high.trans (mul_le_mul_of_nonneg_left hL (sq_nonneg _))

end Englib.Cert
