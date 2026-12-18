/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Log.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Englib.Core.Elementary.RatAbs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Int.Log
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order

/-!
# Exact bounds of logarithms

Two rational numbers around `log q`, for a positive rational `q`, with a proof. Formulas with a
logarithm (the entropy of steam, the speed of a rocket) can then be checked with exact arithmetic.

## Main definitions

* `LogBounds.lo q k n`, `LogBounds.hi q k n`: the bounds, from `q = 2 ^ k * m` and `n` terms of the
  series of `log m`.
* `LogBounds.Ok q k`: `q > 0` and `m` is close enough to 1 (decidable).
* `LogBounds.choose q`: a good `k`.

## Main statements

* `LogBounds.mem`: **`lo q k n ≤ log q ≤ hi q k n`**.

## Implementation notes

`log 2` is bounded by Mathlib's `Real.log_two_gt_d9` and `Real.log_two_lt_d9` (9 digits), so the
bounds are never closer than about `|k| × 5 × 10⁻¹⁰`. The series part shrinks with `n`.

## Tags

logarithm, interval, exact arithmetic

## Summary

- Contents: exact bounds of logarithms
- Results: **`lo ≤ log q ≤ hi`** for any positive rational
-/

@[expose] public section

namespace Englib

namespace LogBounds

open Finset

/-- `x + x² / 2 + … + xⁿ / n`: the series of `-log (1 - x)`. -/
def series (x : ℚ) (n : ℕ) : ℚ := ∑ i ∈ range n, x ^ (i + 1) / (i + 1)

/-- Size of the rest of the series after `n` terms. -/
def rest (q : ℚ) (k : ℤ) (n : ℕ) : ℚ := |gap q k| ^ (n + 1) / (1 - |gap q k|)

/-- The bounds can be used: `q > 0` and `|1 - q / 2 ^ k| < 1`. -/
def Ok (q : ℚ) (k : ℤ) : Prop := 0 < q ∧ |gap q k| < 1

instance (q : ℚ) (k : ℤ) : Decidable (Ok q k) := by unfold Ok; infer_instance

/-- **Lower bound** of `log q`. -/
def lo (q : ℚ) (k : ℤ) (n : ℕ) : ℚ :=
  min (k * log2lo) (k * log2hi) - series (gap q k) n - rest q k n

/-- **Upper bound** of `log q`. -/
def hi (q : ℚ) (k : ℤ) (n : ℕ) : ℚ :=
  max (k * log2lo) (k * log2hi) - series (gap q k) n + rest q k n

/-- A good `k`: then `q / 2 ^ k` lies between 3/4 and 3/2. -/
def choose (q : ℚ) : ℤ := Int.log 2 (q * 4 / 3)

/-- The checker's `seriesQ` (over `ℚ`, in `Defs`) is `series`. -/
theorem seriesQ_eq (x : ℚ) (n : ℕ) : seriesQ x n = series x n := by
  simp only [seriesQ, series, Fin.sum_ofFn, Finset.sum_range]

/-- The checker's `restQ` (over `ℚ`, in `Defs`) is `rest`. -/
theorem restQ_eq (q : ℚ) (k : ℤ) (n : ℕ) : restQ q k n = rest q k n := by
  simp only [restQ, rest, Rat.abs_eq_abs]

/-- The checker's `OkQ` (over `ℚ`, in `Defs`) is `Ok`. -/
theorem OkQ_eq (q : ℚ) (k : ℤ) : OkQ q k = Ok q k := by
  simp only [OkQ, Ok, Rat.abs_eq_abs]

/-- The checker's `loQ` (over `ℚ`, in `Defs`) is `lo`. -/
theorem loQ_eq (q : ℚ) (k : ℤ) (n : ℕ) : loQ q k n = lo q k n := by
  simp only [loQ, lo, seriesQ_eq, restQ_eq]

/-- The checker's `hiQ` (over `ℚ`, in `Defs`) is `hi`. -/
theorem hiQ_eq (q : ℚ) (k : ℤ) (n : ℕ) : hiQ q k n = hi q k n := by
  simp only [hiQ, hi, seriesQ_eq, restQ_eq]

/-- The checker's `natLog2` is `Nat.log 2`. -/
theorem natLog2_eq (n : ℕ) : natLog2 n = Nat.log 2 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [natLog2]
    split
    · rw [ih _ (by omega), Nat.log_of_one_lt_of_le (n := n) (by norm_num) ‹_›]
    · rw [Nat.log_of_lt (by omega)]

/-- The checker's `natClog2` is `Nat.clog 2`. -/
theorem natClog2_eq (n : ℕ) : natClog2 n = Nat.clog 2 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [natClog2]
    split
    · rw [ih _ (by omega), Nat.clog_of_one_lt (n := n) (by norm_num) ‹_›, Nat.add_sub_assoc]
      omega
    · rw [Nat.clog_of_right_le_one (by omega)]

/-- The checker's `chooseQ` (over `ℚ`, in `Defs`, written by hand) is `choose`. -/
theorem chooseQ_eq (q : ℚ) : chooseQ q = choose q := by
  simp only [chooseQ, choose, Int.log, natLog2_eq, natClog2_eq]
  rfl

/-- `k log 2` lies between the two products. -/
lemma mul_log_two_mem (k : ℤ) :
    ((min (k * log2lo) (k * log2hi) : ℚ) : ℝ) ≤ k * Real.log 2 ∧
      k * Real.log 2 ≤ ((max (k * log2lo) (k * log2hi) : ℚ) : ℝ) := by
  have a : ((log2lo : ℚ) : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    rw [log2lo]
    push_cast
    linarith
  have b : Real.log 2 < ((log2hi : ℚ) : ℝ) := by
    have := Real.log_two_lt_d9
    rw [log2hi]
    push_cast
    linarith
  push_cast
  rcases le_total 0 (k : ℝ) with hk | hk
  · constructor
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left a.le hk)
    · exact (mul_le_mul_of_nonneg_left b.le hk).trans (le_max_right _ _)
  · constructor
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left b.le hk)
    · exact (mul_le_mul_of_nonpos_left a.le hk).trans (le_max_left _ _)

/-- **The logarithm lies between the bounds.** -/
theorem mem {q : ℚ} {k : ℤ} (h : Ok q k) (n : ℕ) :
    (lo q k n : ℝ) ≤ Real.log q ∧ Real.log q ≤ hi q k n := by
  obtain ⟨hq, hx⟩ := h
  set x := gap q k with hxdef
  have hx' : |(x : ℝ)| < 1 := by exact_mod_cast hx
  have hm : (q : ℝ) = 2 ^ k * (1 - x) := by
    rw [hxdef, gap]
    push_cast
    field_simp
    ring
  have hpos : (0 : ℝ) < 1 - x := by
    have := neg_abs_le (x : ℝ)
    have := le_abs_self (x : ℝ)
    linarith
  have hlog : Real.log q = k * Real.log 2 + Real.log (1 - x) := by
    rw [hm, Real.log_mul (by positivity) hpos.ne', Real.log_zpow]
  have hs := Real.abs_log_sub_add_sum_range_le hx' n
  have es : (∑ i ∈ range n, (x : ℝ) ^ (i + 1) / (i + 1)) = ((series x n : ℚ) : ℝ) := by
    rw [series]
    push_cast
    rfl
  have er : |(x : ℝ)| ^ (n + 1) / (1 - |(x : ℝ)|) = ((rest q k n : ℚ) : ℝ) := by
    rw [rest, ← hxdef]
    push_cast
    rfl
  rw [es, er] at hs
  have := abs_le.mp hs
  have t := mul_log_two_mem k
  rw [hlog, lo, hi, ← hxdef]
  push_cast at t ⊢
  constructor <;> linarith [this.1, this.2, t.1, t.2]

end LogBounds

end Englib
