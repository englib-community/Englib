/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Formula.Uncertainty
public import Englib.Core.Formula.Uncertainty
public import Englib.Cert.Core.Formula.Robust.Meaning

/-!
# Measurement uncertainty certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.uncL_eq`, `Cert.uncC_eq`, `Cert.VerifiedUncertainty.hsum'`,
  `Cert.VerifiedUncertainty.hlin'`: the checker's fields over Mathlib's definitions.
* `Cert.slope_eq_const`.
* `Cert.VerifiedUncertainty.inBox`.
* `Cert.uncL_nonneg`.
* `Cert.VerifiedUncertainty.defined`: **the model has a value at every point of the ranges**.
* `Cert.VerifiedUncertainty.msq_le_rms`.
* `Cert.VerifiedUncertainty.msq_le`.
* `Cert.VerifiedUncertainty.variance_le_of_linear`.
-/

@[expose] public section

open Englib.Run Englib.Formula MeasureTheory ProbabilityTheory
open Englib.Run Englib.Cert

namespace Englib.Cert

/-- The checker's `uncL` (through `slopeQ` and `absMaxQ`) with Mathlib's definitions. -/
lemma uncL_eq (box : Array (Interval ℚ)) (f : Formula) (j : ℕ) :
    uncL box f j = ((slope box j f).map Uncertainty.absMax).getD 0 := by
  simp only [uncL, slopeQ_eq]
  congr 2
  funext S
  exact Uncertainty.absMaxQ_eq S

/-- The checker's `uncC` (through `slopeQ`) with Mathlib's definitions. -/
lemma uncC_eq (box : Array (Interval ℚ)) (f : Formula) (j : ℕ) :
    uncC box f j = ((slope box j f).map (·.lo)).getD 0 := by
  simp only [uncC, slopeQ_eq]

/-- The checker's sums (`List.ofFn` over `Fin n`) are sums over `Finset.range n`. -/
lemma sum_ofFn_eq (n : ℕ) (g : ℕ → ℚ) :
    (List.ofFn fun (j : Fin n) => g j).sum = ∑ j ∈ Finset.range n, g j := by
  rw [List.sum_ofFn, Fin.sum_univ_eq_sum_range]

/-- `VerifiedUncertainty.hs` with Mathlib's `slope`. -/
lemma VerifiedUncertainty.hs' (V : VerifiedUncertainty) :
    ∀ j < V.box.size, (slope V.box j V.f).isSome := by
  simpa only [slopeQ_eq] using V.hs

/-- `VerifiedUncertainty.hsum` as a sum over `Finset.range`. -/
lemma VerifiedUncertainty.hsum' (V : VerifiedUncertainty) :
    ∑ j ∈ Finset.range V.box.size, uncL V.box V.f j * V.u j ≤ V.rms :=
  (sum_ofFn_eq _ fun j => uncL V.box V.f j * V.u j).symm.le.trans V.hsum

/-- `VerifiedUncertainty.hlin` with Mathlib's `slope` and a sum over `Finset.range`. -/
lemma VerifiedUncertainty.hlin' (V : VerifiedUncertainty) :
    V.independent = true → (∀ j < V.box.size, uncPoint (slope V.box j V.f) = true) ∧
      ∑ j ∈ Finset.range V.box.size, uncC V.box V.f j ^ 2 * V.u j ^ 2 ≤ V.claim ^ 2 := by
  intro hi
  obtain ⟨hp, hs⟩ := V.hlin hi
  exact ⟨by simpa only [slopeQ_eq] using hp,
    (sum_ofFn_eq _ fun j => uncC V.box V.f j ^ 2 * V.u j ^ 2).symm.le.trans hs⟩

/-- A slope range that is a single number is the interval of `uncC`. -/
lemma slope_eq_const {box : Array (Interval ℚ)} {f : Formula} {j : ℕ}
    (h : uncPoint (slope box j f) = true) :
    slope box j f = some (Interval.const (uncC box f j)) := by
  rw [uncC_eq]
  cases hs : slope box j f with
  | none => rw [hs] at h; simp [uncPoint] at h
  | some S =>
    rw [hs] at h
    simp only [uncPoint, decide_eq_true_eq] at h
    simp only [Option.map_some, Option.getD_some, Interval.const]
    cases S
    simp_all

/-- The estimates lie in the box. -/
lemma VerifiedUncertainty.inBox (V : VerifiedUncertainty) :
    InBox V.box (fun j => ((V.est j : ℚ) : ℝ)) := by
  intro j hj
  have := V.hest j hj
  exact ⟨by simp only [toR]; exact_mod_cast this.1, by simp only [toR]; exact_mod_cast this.2⟩

/-- **For all inputs in their ranges, the model is defined**: the claim is never about a value such
as `log (−1)`, which Lean sets to 0. -/
theorem VerifiedUncertainty.defined (V : VerifiedUncertainty) {x : ℕ → ℝ}
    (hx : InBox V.box x) : Formula.Defined x V.f := by
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 V.hdef
  rw [Formula.encloseQ_eq] at hI
  exact Formula.defined_of_enclose hx V.f hI

/-- The bound `Lⱼ` of the size of the slope of input `j` is not negative. -/
lemma uncL_nonneg (box : Array (Interval ℚ)) (f : Formula) (j : ℕ) : 0 ≤ uncL box f j := by
  rw [uncL_eq]
  cases slope box j f with
  | none => simp
  | some S => simp only [Option.map_some, Option.getD_some, Uncertainty.absMax]; positivity

/-- **Any correlation**: for random inputs `X` that stay in their ranges, have
`E[(Xᵢ − x̂ᵢ)²] ≤ uᵢ²`, and agree with the estimates beyond the listed inputs, the mean square
deviation of the result from `f(x̂)` is at most `rms²` (`rms = Σ Lᵢ uᵢ`). -/
theorem VerifiedUncertainty.msq_le_rms (V : VerifiedUncertainty) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ ω, InBox V.box (fun i => X i ω))
    (hout : ∀ j, V.box.size ≤ j → ∀ ω, X j ω = V.est j) (hXm : ∀ i, Measurable (X i))
    (hY : AEStronglyMeasurable (fun ω => eval (fun i => X i ω) V.f) μ)
    (hm : ∀ j < V.box.size, ∫ ω, (X j ω - V.est j) ^ 2 ∂μ ≤ (V.u j : ℝ) ^ 2) :
    ∫ ω, (eval (fun i => X i ω) V.f - eval (fun j => ((V.est j : ℚ) : ℝ)) V.f) ^ 2 ∂μ ≤
      (V.rms : ℝ) ^ 2 := by
  have h := Uncertainty.msq_le V.inBox hX hout hXm hY V.hs' (L := fun j => (uncL V.box V.f j : ℝ))
    (u := fun j => (V.u j : ℝ)) (fun j => by exact_mod_cast uncL_nonneg V.box V.f j)
    (fun j _ S hS => by simp [uncL_eq, hS]) (fun j hj => by exact_mod_cast V.hu j hj) hm
  refine h.trans (pow_le_pow_left₀ ?_ ?_ 2)
  · exact Finset.sum_nonneg fun j hj => mul_nonneg (by exact_mod_cast uncL_nonneg V.box V.f j)
      (by exact_mod_cast (V.hu j (Finset.mem_range.1 hj)).le)
  · have := V.hsum'
    exact_mod_cast this

/-- **Any correlation, as claimed**: when the inputs are not declared independent, the mean
square deviation of the result from `f(x̂)` is at most `u_c²`. -/
theorem VerifiedUncertainty.msq_le (V : VerifiedUncertainty) (hi : V.independent = false)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ ω, InBox V.box (fun i => X i ω))
    (hout : ∀ j, V.box.size ≤ j → ∀ ω, X j ω = V.est j) (hXm : ∀ i, Measurable (X i))
    (hY : AEStronglyMeasurable (fun ω => eval (fun i => X i ω) V.f) μ)
    (hm : ∀ j < V.box.size, ∫ ω, (X j ω - V.est j) ^ 2 ∂μ ≤ (V.u j : ℝ) ^ 2) :
    ∫ ω, (eval (fun i => X i ω) V.f - eval (fun j => ((V.est j : ℚ) : ℝ)) V.f) ^ 2 ∂μ ≤
      (V.claim : ℝ) ^ 2 := by
  refine (V.msq_le_rms hX hout hXm hY hm).trans (pow_le_pow_left₀ ?_ ?_ 2)
  · have h0 : (0 : ℚ) ≤ V.rms := le_trans (Finset.sum_nonneg fun j hj =>
      mul_nonneg (uncL_nonneg V.box V.f j) (V.hu j (Finset.mem_range.1 hj)).le) V.hsum'
    exact_mod_cast h0
  · exact_mod_cast V.hclaim hi

/-- **Independent inputs, linear model**: when the certificate declares the inputs independent,
for pairwise independent random inputs that stay in their ranges, with variance at most `uᵢ²`,
the variance of the result is at most `u_c²`. -/
theorem VerifiedUncertainty.variance_le_of_linear (V : VerifiedUncertainty)
    (hi : V.independent = true) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ ω, InBox V.box (fun i => X i ω))
    (hout : ∀ j, V.box.size ≤ j → ∀ ω, X j ω = V.est j) (hXm : ∀ i, Measurable (X i))
    (hind : Set.Pairwise ↑(Finset.range V.box.size) fun i j => IndepFun (X i) (X j) μ)
    (hv : ∀ j < V.box.size, variance (X j) μ ≤ (V.u j : ℝ) ^ 2) :
    variance (fun ω => eval (fun i => X i ω) V.f) μ ≤ (V.claim : ℝ) ^ 2 := by
  obtain ⟨hp, hs⟩ := V.hlin' hi
  have h := Uncertainty.variance_le_of_linear V.inBox hX hout hXm
    (fun j hj => slope_eq_const (hp j hj)) hind hv
  refine h.trans ?_
  have : ((∑ j ∈ Finset.range V.box.size, uncC V.box V.f j ^ 2 * V.u j ^ 2 : ℚ) : ℝ) ≤
      (V.claim : ℝ) ^ 2 := by exact_mod_cast hs
  push_cast at this
  exact this

end Englib.Cert
