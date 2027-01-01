/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Statistics.Hoeffding.Defs
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Bounds on a mean from samples (Hoeffding)

`n` independent samples of a quantity that always lies between `a` and `b` have an average that
is close to the true mean: if the true mean is at least `m`, an average at most `m − t` has
probability at most `exp(−2 n t² / (b − a)²)` (Hoeffding's inequality, here from Mathlib's
theorem for sub-Gaussian variables). When the recorded samples make this at most `α`, the mean is
below `m` with confidence `1 − α`.

The samples may come from a Monte Carlo simulation or from tests. Nothing is assumed about their
distribution beyond the limits `a` and `b` and their independence.

## Summary

- Contents: bounds on the true mean of a quantity with known limits, from independent samples
- Results: **Hoeffding's inequality: the samples show the bound with the stated confidence**

## Main definitions

* `Hoeffding.meanUp`: the mean of the samples, rounded up to a fine grid.
* `Hoeffding.shows`: whether the samples show at risk `α` that the mean is below `m`.

## Main statements

* `Hoeffding.tail_le`: the probability of an average at most `s` when the mean is at least
  `s + t`.
* `Hoeffding.shows_sound`: when `shows` answers yes, **every law of independent samples within
  the limits and with mean at least `m` gives an average as low as the recorded one with
  probability at most `α`**.

## Implementation notes

One pass over the samples, in integers, and at most `seriesTerms` terms of the exponential
series, whose partial sums are below `e^x`. Rounding the samples up adds at most `(b − a) / 2^32`
to their mean. A bound using the spread of the samples (empirical Bernstein) would be sharper
when they vary little, and is not used.

## References

* W. Hoeffding, "Probability inequalities for sums of bounded random variables", *Journal of the
  American Statistical Association* 58 (1963), 13-30.

## Tags

Monte Carlo, confidence bound, concentration inequality, Hoeffding, uncertainty

## Field

- ANZSRC 2020: 490509 Statistical theory
- MSC 2020: 60E15 Inequalities; stochastic orderings
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Englib.Statistics.Hoeffding

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Hoeffding's inequality for an average.** For independent `X i` between `a` and `b` with the
same mean `m'`: if `s + t ≤ m'`, an average at most `s` has probability at most
`exp(−2 n t² / (b − a)²)`. -/
theorem tail_le {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ) (hind : iIndepFun X μ)
    (hm : ∀ i, AEMeasurable (X i) μ) {a b : ℝ} (hab : a < b)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b) {mean : ℝ} (hmean : ∀ i, μ[X i] = mean)
    {s t : ℝ} (ht : 0 ≤ t) (hs : s + t ≤ mean) :
    μ.real {ω | (∑ i, X i ω) / n ≤ s} ≤ Real.exp (-(2 * n * (t / (b - a)) ^ 2)) := by
  have hsub : ∀ i ∈ Finset.univ, HasSubgaussianMGF (fun ω => mean - X i ω)
      ((‖b - a‖₊ / 2) ^ 2) μ := by
    intro i _
    have h := (hasSubgaussianMGF_of_mem_Icc (hm i) (hb i)).neg
    rw [hmean i] at h
    exact h.congr (ae_of_all _ fun ω => by simp)
  have hindY : iIndepFun (fun i ω => mean - X i ω) μ :=
    hind.comp (fun _ x => mean - x) (fun _ => by fun_prop)
  have hε : (0 : ℝ) ≤ n * t := mul_nonneg (Nat.cast_nonneg n) ht
  have key := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindY hsub hε
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsubset : {ω | (∑ i, X i ω) / n ≤ s} ⊆ {ω | (n : ℝ) * t ≤ ∑ i, (mean - X i ω)} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, div_le_iff₀ hn'] at hω
    rw [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hs hn'.le]
  refine (measureReal_mono hsubset).trans (key.trans_eq ?_)
  congr 1
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hnorm : ‖b - a‖ = b - a := by rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, hnorm,
    NNReal.coe_ofNat]
  field_simp

/-- A partial sum of the series of `e^x` that reaches `target` shows that `e^x` does. -/
theorem reaches_sound {x target : ℚ} (hx : 0 ≤ x) (fuel k : ℕ) (term sum : ℚ)
    (hterm : term = x ^ k / k.factorial)
    (hsum : sum = ∑ i ∈ Finset.range k, x ^ i / (i.factorial : ℚ))
    (h : reaches x target fuel k term sum = true) : (target : ℝ) ≤ Real.exp x := by
  induction fuel generalizing k term sum with
  | zero => simp [reaches] at h
  | succ fuel ih =>
    have hnext : sum + term = ∑ i ∈ Finset.range (k + 1), x ^ i / (i.factorial : ℚ) := by
      rw [Finset.sum_range_succ, hsum, hterm]
    rw [reaches] at h
    split at h
    next hle =>
      have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hx' (k + 1))
      rw [hnext] at hle
      exact_mod_cast hle
    next =>
      refine ih (k + 1) _ _ ?_ hnext h
      rw [hterm, pow_succ, Nat.factorial_succ]
      push_cast
      field_simp

/-- The mean of the samples is at most `meanUp`. -/
theorem sum_le_meanUp {a b : ℚ} (hab : a < b) {xs : List ℚ} (hn : 0 < xs.length) :
    xs.sum / xs.length ≤ meanUp a b xs := by
  have hw : (0 : ℚ) < b - a := sub_pos.mpr hab
  have hG : (0 : ℚ) < gridSteps := by simp [gridSteps]
  have hn' : (0 : ℚ) < xs.length := by exact_mod_cast hn
  have step : ∀ (l : List ℚ) (z : ℤ), (z : ℚ) + (l.sum - l.length * a) / (b - a) * gridSteps
      ≤ (l.foldl (fun s v => s + place a b v) z : ℤ) := by
    intro l
    induction l with
    | nil => simp
    | cons v l ih =>
      intro z
      have hv : (v - a) / (b - a) * gridSteps ≤ (place a b v : ℚ) := Rat.le_ceil
      have h := ih (z + place a b v)
      rw [List.foldl_cons]
      refine le_trans ?_ h
      rw [List.sum_cons, List.length_cons]
      push_cast
      have : (v + l.sum - (l.length + 1) * a) / (b - a) * gridSteps
          = (v - a) / (b - a) * gridSteps + (l.sum - l.length * a) / (b - a) * gridSteps := by
        ring
      rw [this]
      linarith
  have h := step xs 0
  rw [Int.cast_zero, zero_add, div_mul_eq_mul_div, div_le_iff₀ hw] at h
  rw [meanUp, total, div_le_iff₀ hn', add_mul, div_mul_eq_mul_div,
    mul_div_mul_right _ _ hn'.ne' |>.symm, ← sub_le_iff_le_add']
  rw [show (b - a) * ((xs.foldl (fun s v => s + place a b v) 0 : ℤ) : ℚ) * xs.length *
      xs.length / (gridSteps * xs.length * xs.length)
      = (b - a) * ((xs.foldl (fun s v => s + place a b v) 0 : ℤ) : ℚ) / gridSteps by
    field_simp, le_div_iff₀ hG]
  linarith

/-- **The samples show the bound.** When `shows a b m α xs` answers yes, then for every law of
`xs.length` independent samples between `a` and `b` whose mean is at least `m`, an average as low
as that of `xs` has probability at most `α`. -/
theorem shows_sound {a b m α : ℚ} {xs : List ℚ} (h : shows a b m α xs = true)
    (X : Fin xs.length → Ω → ℝ) (hind : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a : ℝ) b) {mean : ℝ} (hmean : ∀ i, μ[X i] = mean)
    (hmn : (m : ℝ) ≤ mean) :
    μ.real {ω | (∑ i, X i ω) / xs.length ≤ (xs.sum : ℝ) / xs.length} ≤ α := by
  simp only [shows, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hab, hn⟩, hα⟩, _⟩, hlt⟩, hr⟩ := h
  set t : ℚ := m - meanUp a b xs with ht
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  set x : ℚ := exponent xs.length a b t with hx
  have hx0 : 0 ≤ x := by
    rw [hx, exponent]
    refine le_min (div_nonneg ?_ (by simp)) (by simp [exponentCap])
    exact_mod_cast Rat.le_floor_iff.mpr (by push_cast; positivity)
  have hexp : ((1 / α : ℚ) : ℝ) ≤ Real.exp x :=
    reaches_sound hx0 seriesTerms 0 1 0 (by simp) (by simp) hr
  have hxle : x ≤ 2 * xs.length * (t / (b - a)) ^ 2 := by
    rw [hx, exponent]
    refine min_le_of_left_le ?_
    rw [div_le_iff₀ (by simp [gridSteps])]
    exact Rat.floor_le _
  have hs : ((xs.sum / xs.length : ℚ) : ℝ) + t ≤ mean := by
    refine le_trans ?_ hmn
    have := sum_le_meanUp hab hn
    exact_mod_cast (show xs.sum / xs.length + t ≤ m by rw [ht]; linarith)
  have htail := tail_le hn X hind hm (show (a : ℝ) < b by exact_mod_cast hab) hb hmean
    (show (0 : ℝ) ≤ t by exact_mod_cast ht0) hs
  rw [Rat.cast_div, Rat.cast_natCast] at htail
  refine htail.trans ?_
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have hy : (x : ℝ) ≤ 2 * xs.length * ((t : ℝ) / (b - a)) ^ 2 := by exact_mod_cast hxle
  rw [Real.exp_neg]
  refine inv_le_of_inv_le₀ hα' ?_
  push_cast at hexp
  rw [one_div] at hexp
  exact hexp.trans (Real.exp_le_exp.mpr hy)

end Englib.Statistics.Hoeffding
