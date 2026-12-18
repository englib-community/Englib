/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.Spares.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Englib.Core.Elementary.Factorial
public import Englib.Core.Elementary.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Cast.Order

/-!
# Enough spare parts for a period

A system has parts that fail now and then. Each failed part is replaced from a stock of spares,
and the stock is not refilled during the period. Do the spares last?

The usual model: failures come at random at a steady rate. If on average `m` parts fail during
the period (`m` = parts in service × failures per part per unit of time × length of the period),
the chance that at most `s` fail, so that `s` spares are enough, is
`e^(−m) · (1 + m + m²/2! + … + mˢ/s!)` (the Poisson distribution).

For several kinds of part failing independently, the chance that every stock lasts is the
product of their chances.

`e^(−m)` is rarely a fraction: the check uses `ExpBounds.expLo`, a fraction below it, so the
chance it computes is never above the true one.

## Main definitions

* `Spares.lastChance m s`: `e^(−m) · Σ_{k ≤ s} mᵏ / k!`, the chance that `s` spares last.
* `Spares.chanceLo m s`: a fraction at most `lastChance m s`.
* `Spares.Check`: the product of the `chanceLo` of all parts is at least the target.

## Main statements

* `Spares.chanceLo_le`: **`chanceLo m s ≤ lastChance m s`**.
* `Spares.target_le`: **the chance that every stock lasts is at least the target.**

## Implementation notes

The model, not checked here: a steady failure rate (no wear-out, no early failures), failures
independent of each other, no refill during the period, repairs not counted.

## Tags

spare parts, stock, Poisson, failure rate, maintenance, logistics

## Summary

- Contents: spare parts for a period (random failures)
- Results: **the chance that every stock lasts is at least the target**

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.Spares

open Finset

/-- `Σ_{k ≤ s} mᵏ / k!`, as a fraction. -/
def partialSum (m : ℚ) (s : ℕ) : ℚ := ∑ k ∈ range (s + 1), m ^ k / k.factorial

/-- The checker's `partialSumQ` (over `ℚ`, in `Defs`) is `partialSum`. -/
theorem partialSumQ_eq (m : ℚ) (s : ℕ) :
    partialSumQ m s = partialSum m s :=
  by simp only [partialSumQ, partialSum, Fin.sum_ofFn, Finset.sum_range, Englib.fact_eq]

/-- **The chance that `s` spares last**, when on average `m` parts fail in the period:
`e^(−m) · Σ_{k ≤ s} mᵏ / k!`. -/
noncomputable def lastChance (m : ℚ) (s : ℕ) : ℝ :=
  Real.exp (-(m : ℝ)) * ∑ k ∈ range (s + 1), (m : ℝ) ^ k / k.factorial

/-- A fraction at most `lastChance m s` (for `m ≥ 0`), and never negative. -/
def chanceLo (m : ℚ) (s : ℕ) : ℚ := max 0 (ExpBounds.expLo (-m) * partialSum m s)

/-- The checker's `chanceLoQ` (over `ℚ`, in `Defs`) is `chanceLo`. -/
theorem chanceLoQ_eq (m : ℚ) (s : ℕ) :
    chanceLoQ m s = chanceLo m s :=
  by simp only [chanceLoQ, chanceLo, Englib.Spares.partialSumQ_eq, Englib.ExpBounds.expLoQ_eq]

/-- **`chanceLo m s ≤ lastChance m s`** for `m ≥ 0`. -/
theorem chanceLo_le {m : ℚ} (hm : 0 ≤ m) (s : ℕ) : (chanceLo m s : ℝ) ≤ lastChance m s := by
  have hsum : (0 : ℝ) ≤ ∑ k ∈ range (s + 1), (m : ℝ) ^ k / k.factorial :=
    Finset.sum_nonneg fun k _ => div_nonneg (pow_nonneg (by exact_mod_cast hm) k) (by positivity)
  have hcast : ((partialSum m s : ℚ) : ℝ) = ∑ k ∈ range (s + 1), (m : ℝ) ^ k / k.factorial := by
    simp [partialSum]
  unfold chanceLo lastChance
  push_cast
  apply max_le (mul_nonneg (Real.exp_pos _).le hsum)
  rw [hcast]
  have := ExpBounds.expLo_le (-m)
  push_cast at this
  exact mul_le_mul_of_nonneg_right this hsum

/-- **The exact check**: every average `m i` is not negative, and the product of the
`chanceLo` is at least `target`. -/
def Check {n : ℕ} (m : Fin n → ℚ) (s : Fin n → ℕ) (target : ℚ) : Prop :=
  (∀ i, 0 ≤ m i) ∧ target ≤ ∏ i, chanceLo (m i) (s i)

/-- The checker's `CheckQ` (over `ℚ`, in `Defs`) is `Check`. -/
theorem CheckQ_eq {n : ℕ} (m : Fin n → ℚ) (s : Fin n → ℕ) (target : ℚ) :
    CheckQ m s target = Check m s target :=
  by simp only [CheckQ, Check, Englib.Spares.chanceLoQ_eq, Fin.prod_ofFn]

instance {n : ℕ} (m : Fin n → ℚ) (s : Fin n → ℕ) (target : ℚ) :
    Decidable (Check m s target) := by
  unfold Check; infer_instance

/-- **The chance that every stock lasts the period is at least the target.** -/
theorem target_le {n : ℕ} {m : Fin n → ℚ} {s : Fin n → ℕ} {target : ℚ}
    (h : Check m s target) : (target : ℝ) ≤ ∏ i, lastChance (m i) (s i) := by
  obtain ⟨hm, ht⟩ := h
  calc (target : ℝ) ≤ ((∏ i, chanceLo (m i) (s i) : ℚ) : ℝ) := by exact_mod_cast ht
    _ = ∏ i, (chanceLo (m i) (s i) : ℝ) := by push_cast; rfl
    _ ≤ ∏ i, lastChance (m i) (s i) := by
      apply Finset.prod_le_prod₀
      · intro i _
        have : (0 : ℚ) ≤ chanceLo (m i) (s i) := le_max_left _ _
        exact_mod_cast this
      · intro i _
        exact chanceLo_le (hm i) (s i)

end Englib.Spares
