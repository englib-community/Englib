/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FiniteElement.ElasticTriError
public import Englib.Core.FiniteElement.ElasTri
public import Englib.Core.FiniteElement.ElasTriLower
public import Englib.Core.FiniteElement.TriCover

/-!
# ElasticTriError: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedElasticTri.energy_le`: **the energy of the error is at most `tol²`**.
* `Cert.VerifiedElasticTri.integral_union`: the triangles do not overlap.
* `Cert.VerifiedElasticLower.energy_ge`: **the energy of the error is at least `lo²`** (optional
  `lower`).
* `Cert.VerifiedElasticRec.effectivity`: **the effectivity index of a stress estimate made from
  a recovered stress (Zienkiewicz–Zhu) lies in a proved range** (optional `recovered`).
-/

@[expose] public section

open Englib.Run Englib.Cert MeasureTheory

namespace Englib.Cert

/-- The checks of the mesh, in the model's words. -/
theorem VerifiedElasticTri.ok' (V : VerifiedElasticTri) : V.M.ok = true :=
  V.M.okPar_eq ▸ V.ok

/-- The bound, in the model's words: `η² ≤ tol²`. -/
theorem VerifiedElasticTri.bound' (V : VerifiedElasticTri) : V.M.eta2 ≤ V.tol ^ 2 :=
  V.M.eta2_le_eta2Up.trans (V.M.eta2Par_eq ▸ V.bound)

/-- **The energy of the error is at most `tol²`**: for every true displacement `u` of the model
(`ElasTri.Sol`: each part continuous on each triangle, with strains of finite energy, `u = g`
where fixed, and the principle of virtual work holding),
`Σ ∫ ε(u − u_h) · C ε(u − u_h) ≤ tol²` over the triangles. -/
theorem VerifiedElasticTri.energy_le (V : VerifiedElasticTri) (S : ElasTri.Sol V.M) :
    S.energy ≤ (V.tol : ℝ) ^ 2 :=
  (S.energy_le V.ok').trans (by exact_mod_cast V.bound')

/-- **The triangles do not overlap**: two of them meet on a set of zero area, so a sum of
integrals over the triangles is the integral over the region they make up. -/
theorem VerifiedElasticTri.integral_union (V : VerifiedElasticTri) {f : ℝ × ℝ → ℝ}
    (hf : ∀ k < V.M.n, IntegrableOn f (V.M.T k)) :
    ∫ z in V.M.shape.region, f z = ∑ k ∈ Finset.range V.M.n, ∫ z in V.M.T k, f z :=
  V.M.shape.integral_union (V.M.shape.sepOk_of_sepFast (V.M.shape.sepFastQ_eq ▸ V.sep)) hf

/-- **The energy of the error is at least `lo²`**: for every true displacement `u` of the model,
`lo² ≤ Σ ∫ ε(u − u_h) · C ε(u − u_h)`. -/
theorem VerifiedElasticLower.energy_ge (L : VerifiedElasticLower) (S : ElasTri.Sol L.V.M) :
    (L.lo : ℝ) ^ 2 ≤ S.energy := by
  have hr := L.V.M.lowerResPar_le L.w1 L.w2
  have hN := L.V.M.lowerNorm_le L.w1 L.w2
  refine S.lower_le L.V.ok' L.test (lt_of_lt_of_le L.res_pos hr) ?_
  have h0 := L.res_pos
  have h1 : L.lo ^ 2 * L.V.M.lowerNorm L.w1 L.w2 ≤ L.lo ^ 2 * L.V.M.lowerNormPar L.w1 L.w2 :=
    mul_le_mul_of_nonneg_left hN (sq_nonneg _)
  have h2 : L.V.M.lowerResPar L.w1 L.w2 ^ 2 ≤ L.V.M.lowerRes L.w1 L.w2 ^ 2 :=
    pow_le_pow_left₀ h0.le hr 2
  exact h1.trans (L.bound.trans h2)

/-- **The effectivity index of the stress estimate lies in `[tlo, thi]`**: for every true
displacement `u` of the model, with `E = Σ ∫ ε(u − u_h) · C ε(u − u_h)` and the estimate
`η*² = Σ ∫ (σ* − C ε(u_h)) · S (σ* − C ε(u_h))` of the recovered stress `σ*`,
`tlo² E ≤ η*² ≤ thi² E`; that is, `tlo ≤ η* / √E ≤ thi` when `E > 0`. -/
theorem VerifiedElasticRec.effectivity (R : VerifiedElasticRec) (S : ElasTri.Sol R.L.V.M) :
    (R.tlo : ℝ) ^ 2 * S.energy ≤ ((R.L.V.M.withStress R.rxx R.ryy R.rxy).eta2 : ℝ) ∧
      ((R.L.V.M.withStress R.rxx R.ryy R.rxy).eta2 : ℝ) ≤ (R.thi : ℝ) ^ 2 * S.energy := by
  set W := R.L.V.M.withStress R.rxx R.ryy R.rxy
  have hE := R.L.V.energy_le S
  have hL := R.L.energy_ge S
  have hd := R.L.V.M.recDownPar_le R.rxx R.ryy R.rxy
  have hu : W.eta2 ≤ W.eta2Par := W.eta2Par_eq ▸ W.eta2_le_eta2Up
  have low : ((R.tlo ^ 2 * R.L.V.tol ^ 2 : ℚ) : ℝ) ≤ (W.eta2 : ℝ) := by
    exact_mod_cast R.low.trans hd
  have high : (W.eta2 : ℝ) ≤ ((R.thi ^ 2 * R.L.lo ^ 2 : ℚ) : ℝ) := by
    exact_mod_cast hu.trans R.high
  push_cast at low high
  constructor
  · exact (mul_le_mul_of_nonneg_left hE (sq_nonneg _)).trans low
  · exact high.trans (mul_le_mul_of_nonneg_left hL (sq_nonneg _))

end Englib.Cert
