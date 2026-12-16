/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Finance.RealRate.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Real interest rates

A nominal rate `i` with inflation `π` gives the real rate `r` with `(1 + r)(1 + π) = 1 + i`
(Fisher), so `r = (i − π) / (1 + π)`. With inflation not negative, the real rate is at most the
simple difference `i − π` when that difference is not negative.

## Main definitions

* `RealRate.real`.

## Main statements

* `RealRate.real_mul`: **Fisher's relation**, `(1 + r)(1 + π) = 1 + i`.
* `RealRate.real_le_sub`: the real rate is at most `i − π`.

## Implementation notes

Rates over the same period; expected and realised inflation differ.

## Tags

real interest rate, inflation, Fisher equation

## Summary

- Contents: real rate from a nominal rate and inflation
- Results: **Fisher's relation**

## Field

ANZSRC 2020 `350202`
-/

@[expose] public section

namespace Englib

namespace RealRate

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Real rate: nominal rate `i`, inflation `π`. -/
def real (i π : K) : K := (i - π) / (1 + π)

/-- The checker's `realQ` (over `ℚ`, in `Defs`) is `real`. -/
theorem realQ_eq (i π : ℚ) :
    realQ i π = real i π := rfl

omit [IsStrictOrderedRing K] in
/-- **Fisher's relation.** -/
theorem real_mul {i π : K} (h : 0 < 1 + π) : (1 + real i π) * (1 + π) = 1 + i := by
  unfold real
  field_simp
  ring

/-- With `π ≥ 0` and `i ≥ π`, the real rate is at most `i − π`. -/
theorem real_le_sub {i π : K} (hπ : 0 ≤ π) (h : π ≤ i) : real i π ≤ i - π := by
  unfold real
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end RealRate

end Englib
