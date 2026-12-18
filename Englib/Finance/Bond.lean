/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Finance.Bond.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Bond prices

A bond pays a coupon `c` at the end of each of `n` years and its face value `F` at the end.

## Main definitions

* `Bond.price`: sum of the payments discounted at the yield `y`.

## Main statements

* `Bond.price_par`: **a coupon equal to `y F` gives the price `F`** (the bond sells at par).
* `Bond.price_anti`: higher yields, lower prices.

## Implementation notes

Annual coupons, price on a coupon date (no accrued interest), no default.

## Tags

bond, yield, present value, finance

## Summary

- Contents: bond prices
- Results: **a bond paying its yield is worth its face value**; higher yields, lower prices

## Field

ANZSRC 2020 `350202`
-/

@[expose] public section

namespace Englib

namespace Bond

open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Price: coupon `c`, face value `F`, yield `y`, years `n`. -/
def price (c F y : K) (n : ℕ) : K :=
  ∑ k ∈ range n, c / (1 + y) ^ (k + 1) + F / (1 + y) ^ n

/-- The checker's `priceQ` (over `ℚ`, in `Defs`) is `price`. -/
theorem priceQ_eq (c F y : ℚ) (n : ℕ) :
    priceQ c F y n = price c F y n := by simp only [priceQ, price, Fin.sum_ofFn, Finset.sum_range]

/-- **A bond paying its yield is worth its face value.** -/
theorem price_par {F y : K} (hy : 0 < 1 + y) (n : ℕ) : price (y * F) F y n = F := by
  induction n with
  | zero => simp [price]
  | succ n ih =>
    unfold price at ih ⊢
    rw [sum_range_succ]
    have hp : (1 + y) ^ n ≠ 0 := pow_ne_zero _ hy.ne'
    have e : y * F / (1 + y) ^ (n + 1) + F / (1 + y) ^ (n + 1) = F / (1 + y) ^ n := by
      rw [pow_succ]
      field_simp
      ring
    linarith

/-- Higher yields, lower prices. -/
theorem price_anti {c F y y' : K} (hc : 0 ≤ c) (hF : 0 ≤ F) (hy : 0 < 1 + y) (h : y ≤ y')
    (n : ℕ) : price c F y' n ≤ price c F y n := by
  unfold price
  have hp : ∀ m : ℕ, (1 + y) ^ m ≤ (1 + y') ^ m := fun m => pow_le_pow_left₀ hy.le (by linarith) m
  apply add_le_add
  · apply sum_le_sum
    intro k _
    exact div_le_div_of_nonneg_left hc (by positivity) (hp _)
  · exact div_le_div_of_nonneg_left hF (by positivity) (hp _)

end Bond

end Englib
