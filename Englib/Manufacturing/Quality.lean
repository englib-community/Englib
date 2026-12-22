/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Manufacturing.Quality.Defs
public import Englib.Core.Statistics.Binomial
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Quality control

## Main definitions

* `Quality.accept`: chance to accept a batch from a sample.
* `Quality.Plan`, `Quality.Plan.Check`: exact check of a sampling plan.

## Main statements

* `Quality.accept_anti`: **worse batches are accepted less often**.
* `Quality.Plan.ok`: both risks are within their limits.
* `Quality.chebyshev`: how many values can be far from the mean.

## Implementation notes

Parts are independent, and the batch is much larger than the sample. No standard is checked.

## Tags

quality, acceptance sampling, Chebyshev

## Summary

- Contents: quality control
- Results: **both risks of a sampling plan**; Chebyshev

## Field

ANZSRC 2020 `401409`
-/

@[expose] public section

open Finset

namespace Englib

namespace Quality

/-- Chance of at most `c` bad parts among `n`, each bad with chance `p`: the batch is accepted.
The binomial `P(X ≤ c)` of `Englib.Core.Statistics.Binomial`. -/
abbrev accept {K : Type} [Field K] (n c : ℕ) (p : K) : K := Statistics.cdf n c p

section Order

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p q : K}

/-- **Worse batches are accepted less often** (`Statistics.cdf_antitone`). -/
theorem accept_anti (n c : ℕ) (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ 1) :
    accept n c q ≤ accept n c p :=
  Statistics.cdf_antitone n c h0 hpq h1

/-- **Far values are few** (Chebyshev): the number of values at least `d` away from `m`. -/
theorem chebyshev {ι : Type} [Fintype ι] (x : ι → K) (m : K) {d : K} (hd : 0 ≤ d) :
    (#{i | d ≤ |x i - m|} : K) * d ^ 2 ≤ ∑ i, (x i - m) ^ 2 := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun i hi => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _)
  rw [← sq_abs (x i - m)]
  exact pow_le_pow_left₀ hd (mem_filter.mp hi).2 2

end Order

namespace Plan

variable (c : Plan)

/-- **Exact check.** -/
def Check : Prop :=
  c.Sound ∧ 1 - c.refuse ≤ accept c.size c.allowed c.good ∧
    accept c.size c.allowed c.bad ≤ c.miss

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

/-- The checker's `CheckQ` (over `ℚ`, in `Defs`, written by hand) is `Check`. -/
theorem CheckQ_eq : c.CheckQ = c.Check := by simp only [CheckQ, Check, Statistics.binomCdf_eq]

variable {c}

/-- The chance is the same number in the rational and real numbers. -/
theorem cast_accept (n k : ℕ) (p : ℚ) : ((accept n k p : ℚ) : ℝ) = accept n k (p : ℝ) :=
  Statistics.cdf_cast n k p

/-- **Both risks are within their limits**: good batches are rarely refused and bad ones rarely
accepted. -/
theorem ok (h : c.Check) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (p ≤ c.good → 1 - accept c.size c.allowed p ≤ c.refuse) ∧
      (c.bad ≤ p → accept c.size c.allowed p ≤ c.miss) := by
  obtain ⟨⟨-, g1, b0, -⟩, hg, hb⟩ := h
  have hg' : 1 - (c.refuse : ℝ) ≤ accept c.size c.allowed (c.good : ℝ) := by
    rw [← cast_accept]
    exact_mod_cast hg
  have hb' : accept c.size c.allowed (c.bad : ℝ) ≤ c.miss := by
    rw [← cast_accept]
    exact_mod_cast hb
  constructor
  · intro hp
    linarith [accept_anti c.size c.allowed h0 hp (by exact_mod_cast g1)]
  · intro hp
    exact (accept_anti c.size c.allowed (by exact_mod_cast b0) hp h1).trans hb'

end Plan

end Quality

end Englib
