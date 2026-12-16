/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.IndustrialBiotech.Sterilization.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Sterilization

Heat or radiation kills microbes at a steady rate: each D-value of time (the decimal reduction
time) cuts the number alive by a factor 10. After `n` D-values, `N₀ / 10ⁿ` are left.

## Main definitions

* `Sterilization.survivors`: `N₀ / 10ⁿ`.

## Main statements

* `Sterilization.le_iff`: **at most `T` survivors exactly when `N₀ ≤ T × 10ⁿ`**.
* `Sterilization.anti`: more reductions, fewer survivors.

## Implementation notes

Whole numbers of D-values. The factor 10 is the definition of the D-value. First-order death only.

## Tags

sterilization, D-value, log reduction

## Summary

- Contents: decimal reductions in sterilization
- Results: **after `n` decimal reductions `N₀ / 10ⁿ` survive; more reductions, fewer survivors**

## Field

ANZSRC 2020 `310699`
-/

@[expose] public section

namespace Englib

namespace Sterilization

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Survivors after `n` decimal reductions: `N₀ / 10ⁿ`. -/
def survivors (N₀ : K) (n : ℕ) : K := N₀ / 10 ^ n

/-- The checker's `survivorsQ` (over `ℚ`, in `Defs`) is `survivors`. -/
theorem survivorsQ_eq (N₀ : ℚ) (n : ℕ) :
    survivorsQ N₀ n = survivors N₀ n := rfl

/-- **At most `T` survivors exactly when `N₀ ≤ T × 10ⁿ`.** -/
theorem le_iff (N₀ T : K) (n : ℕ) : survivors N₀ n ≤ T ↔ N₀ ≤ T * 10 ^ n :=
  div_le_iff₀ (by positivity)

/-- More reductions, fewer survivors. -/
theorem anti {N₀ : K} (hN : 0 ≤ N₀) {n m : ℕ} (h : n ≤ m) : survivors N₀ m ≤ survivors N₀ n :=
  div_le_div_of_nonneg_left hN (by positivity) (pow_le_pow_right₀ (by norm_num) h)

end Sterilization

end Englib
