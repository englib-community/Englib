/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Finance.Returns.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Compounding returns

Returns `r₁`, `r₂` in two periods compound to `(1 + r₁)(1 + r₂) - 1`. Averaging the returns
overstates the compounded growth when they vary.

## Main definitions

* `Returns.compound`.

## Main statements

* `Returns.compound_le`: **`(1 + r₁)(1 + r₂) ≤ (1 + (r₁ + r₂)/2)²`**: the mean return overstates
  the growth unless the returns are equal.
* `Returns.compound_comm`: the order of the periods does not matter.

## Tags

financial econometrics, returns, compounding, volatility drag

## Summary

- Contents: compounding of returns
- Results: **the compounded growth is at most the square of the mean growth**

## Field

ANZSRC 2020 `350203`
-/

@[expose] public section

namespace Englib

namespace Returns

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Compounded return over two periods. -/
def compound (r₁ r₂ : K) : K := (1 + r₁) * (1 + r₂) - 1

/-- The checker's `compoundQ` (over `ℚ`, in `Defs`) is `compound`. -/
theorem compoundQ_eq (r₁ r₂ : ℚ) :
    compoundQ r₁ r₂ = compound r₁ r₂ := rfl

/-- **The compounded growth is at most the square of the mean growth.** -/
theorem compound_le (r₁ r₂ : K) : 1 + compound r₁ r₂ ≤ (1 + (r₁ + r₂) / 2) ^ 2 := by
  unfold compound
  nlinarith [sq_nonneg (r₁ - r₂)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The order of the periods does not matter. -/
theorem compound_comm (r₁ r₂ : K) : compound r₁ r₂ = compound r₂ r₁ := by
  unfold compound
  ring

end Returns

end Englib
