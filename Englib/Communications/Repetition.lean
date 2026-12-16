/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Communications.Repetition.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Repetition codes

Sending each bit three times and deciding by majority fails when two or three copies flip. With
independent flips of probability `p` the error is `3 p² − 2 p³`, never more than `p` when
`p ≤ 1/2`.

## Main definitions

* `Repetition.error`.

## Main statements

* `Repetition.error_le`: **the code never makes things worse** for `p ≤ 1/2`.

## Implementation notes

Independent errors on a binary channel; bursts flip several copies together.

## Tags

repetition code, majority vote, bit error rate, channel coding

## Summary

- Contents: error of the triple repetition code
- Results: **never worse than one copy for `p ≤ 1/2`**

## Field

ANZSRC 2020 `400602`
-/

@[expose] public section

namespace Englib

namespace Repetition

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Error of majority decoding over three copies: two or three flipped. -/
def error (p : K) : K := 3 * p ^ 2 * (1 - p) + p ^ 3

/-- The checker's `errorQ` (over `ℚ`, in `Defs`) is `error`. -/
theorem errorQ_eq (p : ℚ) :
    errorQ p = error p := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The error is `3 p² − 2 p³`. -/
theorem error_eq (p : K) : error p = 3 * p ^ 2 - 2 * p ^ 3 := by
  unfold error
  ring

/-- **The code never makes things worse** for `0 ≤ p ≤ 1/2`. -/
theorem error_le {p : K} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) : error p ≤ p := by
  rw [error_eq]
  have : p - (3 * p ^ 2 - 2 * p ^ 3) = p * (1 - p) * (1 - 2 * p) := by ring
  have : 0 ≤ p * (1 - p) * (1 - 2 * p) :=
    mul_nonneg (mul_nonneg h0 (by linarith)) (by linarith)
  linarith

end Repetition

end Englib
