/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Validation.Prediction
public import Englib.Cert.Core.FiniteElement.TriError.Meaning
public import Englib.Cert.Core.Validation.FewTests.Meaning
public import Englib.Core.FiniteElement.TriScale
public import Englib.Core.Validation.Prediction

/-!
# What a verified `prediction` certificate proves

The meaning of `Englib.Cert.Core.Validation.Prediction`, apart so that the checker runs without
Mathlib.

## Main statements

* `Cert.VerifiedPrediction.within`: **the real quantity is within its limits for all inputs in their
  ranges**, if the error of the model has the assumed slopes and each measured value is within
  its uncertainty.
* `Cert.VerifiedPrediction.answer_scale`: the model used there is the exact answer of the equations
  for the loads and coefficients in question, not a formula assumed to be so.
-/

@[expose] public section

namespace Englib.Cert

open Englib.FewTests Englib.Prediction Englib.HyperTri

namespace VerifiedPrediction

variable (V : VerifiedPrediction)

/-- The dual problem of the numerical part, which holds the weights of the quantity. -/
def dual : Mesh :=
  V.G.V.M.withDual V.G.w0 V.G.wx V.G.wy V.G.zh V.G.dsx V.G.dsy

/-- **The exact model**: the answer of the equations for the solution `S` of the numerical problem,
times the factor of the inputs `x`. -/
noncomputable def answer (S : Sol V.G.V.M) (x : Fin V.T.P.n → ℝ) : ℝ :=
  V.scale * S.goal V.dual * factor V.I x

/-- The numerical problem scales. -/
theorem mesh_scales : V.G.V.M.Scales := by
  have h := V.scales
  simp only [scalesB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨fun k hk => (h.2 k hk).1.1, fun k hk => (h.2 k hk).1.2, fun k hk => (h.2 k hk).2,
    Poly2.ev_eq_zero_of_isZero _ h.1⟩

/-- **The model is the exact answer of the equations at other loads and coefficients**: if the
inputs `x` change the load by `l` and the coefficient by `k`, and `S` solves the problem so
changed, its quantity is `answer` at `x`. -/
theorem answer_scale {l k : ℚ} (hl : l ≠ 0) (hk : k ≠ 0) (S : Sol (V.G.V.M.scale l k))
    {x : Fin V.T.P.n → ℝ} (hx : factor V.I x = l / k) :
    V.scale * S.goal V.dual = V.answer (S.unscale V.mesh_scales hl) x := by
  rw [answer, hx, S.goal_scale V.mesh_scales hl hk]
  ring

/-- **The real quantity is within its limits for all inputs in their ranges.** `g` is the real
quantity as a function of the inputs, `S` the solution of the equations and `Z` that of the dual
problem. The hypotheses are what no computation can show: the error of the model has the assumed
slopes (`hs`), and in each test the real quantity was within the stated uncertainty of the
measured value, at some point of the box of the test (`ht`). -/
theorem within (S : Sol V.G.V.M) (Z : Sol V.dual) {g : (Fin V.T.P.n → ℝ) → ℝ}
    (hs : HasSlopes V.T.P.slope (boxSet V.T.P.n V.T.P.region) fun x => V.answer S x - g x)
    (ht : ∀ i < V.T.P.tests.size,
      ∃ ξ ∈ boxSet V.T.P.n (V.T.P.tests.getD i default).range,
        |g ξ - (V.T.readings.getD i default).measured| ≤
          (V.T.readings.getD i default).uncertainty)
    {x : Fin V.T.P.n → ℝ} (hx : InBox V.use x) :
    (∀ l ∈ V.low, (l : ℝ) ≤ g x) ∧ ∀ u ∈ V.high, g x ≤ (u : ℝ) := by
  have hq := V.G.within S Z
  have hd : x ∈ boxSet V.T.P.n V.T.P.dom := by
    have h := V.covers
    simp only [coversUse, boxAt, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.and_eq_true] at h
    exact ⟨fun j => (Rat.cast_le.2 (of_decide_eq_true (h j).1)).trans (hx j).1,
      fun j => (hx j).2.trans (Rat.cast_le.2 (of_decide_eq_true (h j).2))⟩
  have he := V.T.error_le V.hE hs (fun i hi => by
    obtain ⟨ξ, hξ, hg⟩ := ht i hi
    refine ⟨ξ, hξ, hg, fun p hp => ?_⟩
    have h := V.tests
    simp only [List.all_eq_true, List.mem_range] at h
    have h := h i hi
    simp only [testOfModel, Bool.and_eq_true, Option.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨m1, m2⟩ := modelIn_mem (x := ξ) (q := (V.G.lo, V.G.hi)) h.1 (fun j => ⟨hξ.1 j, hξ.2 j⟩)
      V.scale hq.1 hq.2
    have h1 : ((p - (V.T.readings.getD i default).predictedUncertainty : ℚ) : ℝ) ≤ _ :=
      Rat.cast_le.2 (h.2 p hp).1
    have h2 : _ ≤ ((p + (V.T.readings.getD i default).predictedUncertainty : ℚ) : ℝ) :=
      Rat.cast_le.2 (h.2 p hp).2
    have a1 : _ ≤ V.answer S ξ := h1.trans m1
    have a2 : V.answer S ξ ≤ _ := m2.trans h2
    push_cast at a1 a2
    exact abs_le.2 ⟨by linarith, by linarith⟩) x hd
  obtain ⟨m1, m2⟩ := modelIn_mem (q := (V.G.lo, V.G.hi)) V.box hx V.scale hq.1 hq.2
  exact Prediction.within V.ok m1 m2 he

end VerifiedPrediction

end Englib.Cert
