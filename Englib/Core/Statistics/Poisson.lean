/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Statistics.Poisson.Defs
public import Englib.Core.Elementary.Exp
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Poisson tails: events in an exposure

Events (failures, faults, accidents) that occur at a constant rate `λ`, independently, over an
exposure `T` (hours, kilometres, demands): their number follows the Poisson distribution with
mean `m = λ T` (Mathlib's `ProbabilityTheory.poissonMeasure`). The probability of at most `k`
events is `e^{−m} Σ_{i ≤ k} mⁱ / i!`; this file proves that it **decreases as `m` grows**
(`cdf_antitoneOn`, from its derivative `−e^{−m} mᵏ / k!`), and bounds it above with a certified
upper bound on `e^{−m}` (`poissonCdfHi`). So one computation at `mᵤ` bounds every mean beyond:
if at most `k` events has probability at most `α` when `mᵤ` are expected, the observation of at
most `k` events rejects every mean `m ≥ mᵤ` at level `α`, and `mᵤ / T` is an upper confidence
bound at level `1 − α` on the rate (with no event: `e^{−mᵤ} ≤ α`, the time-terminated test with
no failure).

## Main definitions

* `Statistics.expPartial`, `Statistics.poissonCdfHi` (the checker's, in `Defs`).
* `Statistics.poissonCdf k m`: `e^{−m} Σ_{i ≤ k} mⁱ / i!` over the reals.

## Main statements

* `Statistics.poissonMeasure_Iic`: Mathlib's Poisson distribution gives `{0, …, k}` the
  probability `poissonCdf k m`.
* `Statistics.poissonCdf_antitoneOn`: **the probability of at most `k` events decreases as the
  mean grows.**
* `Statistics.poissonMeasure_Iic_le_of_le`: one certified value at `mᵤ` bounds every mean
  `m ≥ mᵤ`.

## Implementation notes

The model is the homogeneous Poisson process: a constant rate, events independent of each other
and of the past. That the rate is constant over the exposure (no wear-in or wear-out), and that
every event was counted, is evidence, not proved.

## Tags

Poisson distribution, failure rate, MTBF, confidence bound, reliability demonstration

## Summary

- Contents: Poisson tails `P(N ≤ k)`, exact partial sums and a certified bound on `e^{−m}`
- Results: **`P(N ≤ k)` decreases as the mean grows**, so one certified value bounds every
  rate beyond it
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Finset Real
open scoped NNReal Nat

namespace Englib

namespace Statistics

/-- `Σ_{i ≤ k} mⁱ / i!`, over the reals. -/
noncomputable def expSum (k : ℕ) (m : ℝ) : ℝ := ∑ i ∈ range (k + 1), m ^ i / (i ! : ℝ)

/-- `P(N ≤ k) = e^{−m} Σ_{i ≤ k} mⁱ / i!` for a Poisson count `N` of mean `m`. -/
noncomputable def poissonCdf (k : ℕ) (m : ℝ) : ℝ := exp (-m) * expSum k m

/-- The checker's `expPartial` is `expSum`. -/
theorem expPartial_cast (m : ℚ) (k : ℕ) : ((expPartial m k : ℚ) : ℝ) = expSum k m := by
  unfold expPartial expSum
  simp only [Fin.sum_ofFn]
  push_cast
  rw [Finset.sum_range]
  simp [Englib.fact_eq]

/-- **Mathlib's Poisson distribution of mean `r` gives `{0, …, k}` the probability
`poissonCdf k r`.** -/
theorem poissonMeasure_Iic (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r).real (Set.Iic k) = poissonCdf k r := by
  rw [poissonCdf, expSum, mul_sum, ← Finset.coe_Iic, ← sum_measureReal_singleton,
    ← Nat.range_succ_eq_Iic]
  refine sum_congr rfl fun i _ => ?_
  rw [poissonMeasure_real_singleton]
  ring

/-- `expSum k m ≥ 0` for `m ≥ 0`. -/
theorem expSum_nonneg (k : ℕ) {m : ℝ} (hm : 0 ≤ m) : 0 ≤ expSum k m :=
  sum_nonneg fun i _ => by positivity

/-- The derivative of `Σ_{i ≤ k + 1} mⁱ / i!` is `Σ_{i ≤ k} mⁱ / i!`. -/
theorem hasDerivAt_expSum (k : ℕ) (m : ℝ) : HasDerivAt (expSum (k + 1)) (expSum k m) m := by
  induction k with
  | zero =>
    have e : expSum 1 = fun x => 1 + x := by funext x; simp [expSum, sum_range_succ]
    rw [e]
    simpa [expSum] using (hasDerivAt_id m).const_add 1
  | succ k ih =>
    have e : expSum (k + 2) = fun x => expSum (k + 1) x + x ^ (k + 2) / ((k + 2) ! : ℝ) := by
      funext x; simp only [expSum]; rw [sum_range_succ _ (k + 2)]
    rw [e]
    have h := ih.add ((hasDerivAt_pow (k + 2) m).div_const ((k + 2) ! : ℝ))
    convert h using 1
    simp only [expSum]
    rw [sum_range_succ _ (k + 1), Nat.factorial_succ (k + 1)]
    push_cast
    field_simp
    ring

/-- **The derivative of `P(N ≤ k)` in the mean is `−e^{−m} mᵏ / k!`.** -/
theorem hasDerivAt_poissonCdf (k : ℕ) (m : ℝ) :
    HasDerivAt (poissonCdf k) (-(exp (-m) * m ^ k / (k ! : ℝ))) m := by
  have he : HasDerivAt (fun x => exp (-x)) (-exp (-m)) m := by
    simpa using (hasDerivAt_neg m).exp
  cases k with
  | zero =>
    have e : poissonCdf 0 = fun x => exp (-x) := by funext x; simp [poissonCdf, expSum]
    rw [e]; simpa using he
  | succ k =>
    have e : poissonCdf (k + 1) = fun x => exp (-x) * expSum (k + 1) x := rfl
    rw [e]
    have h := he.mul (hasDerivAt_expSum k m)
    convert h using 1
    rw [show expSum (k + 1) m = expSum k m + m ^ (k + 1) / ((k + 1) ! : ℝ) by
      simp only [expSum]; rw [sum_range_succ]]
    ring

/-- **The probability of at most `k` events decreases as the mean grows**, for means `≥ 0`. -/
theorem poissonCdf_antitoneOn (k : ℕ) : AntitoneOn (poissonCdf k) (Set.Ici 0) := by
  have hd : ∀ x, HasDerivAt (poissonCdf k) (-(exp (-x) * x ^ k / (k ! : ℝ))) x :=
    hasDerivAt_poissonCdf k
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(hd x).deriv]
  have : 0 ≤ exp (-x) * x ^ k / (k ! : ℝ) := by
    have := le_of_lt (Set.mem_Ioi.mp hx); positivity
  linarith

/-- The checker's bound is above the probability: `poissonCdf k m ≤ poissonCdfHi m k`. -/
theorem poissonCdf_le_hi {m : ℚ} (hm : 0 ≤ m) (k : ℕ) :
    poissonCdf k m ≤ ((poissonCdfHi m k : ℚ) : ℝ) := by
  unfold poissonCdfHi
  rw [Rat.cast_mul, expPartial_cast, ExpBounds.expHiQ_eq, poissonCdf]
  have h := ExpBounds.le_expHi (-m)
  push_cast at h
  exact mul_le_mul_of_nonneg_right h (expSum_nonneg k (by exact_mod_cast hm))

/-- **One certified value bounds every larger mean**: if the checker's bound on `P(N ≤ k)` at
mean `mᵤ` is at most `α`, then `P(N ≤ k) ≤ α` for every Poisson mean `r ≥ mᵤ`. -/
theorem poissonMeasure_Iic_le_of_le {k : ℕ} {mu : ℚ} {α : ℝ} (h0 : 0 ≤ mu)
    (h : ((poissonCdfHi mu k : ℚ) : ℝ) ≤ α) (r : ℝ≥0) (hr : (mu : ℝ) ≤ r) :
    (poissonMeasure r).real (Set.Iic k) ≤ α := by
  rw [poissonMeasure_Iic]
  have h0' : (0 : ℝ) ≤ mu := by exact_mod_cast h0
  calc poissonCdf k r ≤ poissonCdf k mu :=
        poissonCdf_antitoneOn k (Set.mem_Ici.mpr h0') (Set.mem_Ici.mpr (h0'.trans hr)) hr
    _ ≤ _ := poissonCdf_le_hi h0 k
    _ ≤ α := h

end Statistics

end Englib
