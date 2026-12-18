/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Manufacturing.Packaging.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Stacking boxes

The bottom box of a stack carries all the boxes above it.

## Main definitions

* `Packaging.bottomLoad`: load on the bottom box of `n` boxes of weight `w`.
* `Packaging.maxStack`: highest stack for a box strength and a safety factor.

## Main statements

* `Packaging.maxStack_safe`: **the bottom box holds the stack**, with the safety factor.
* `Packaging.maxStack_max`: one more box would be too many.

## Implementation notes

The strength `bct` (box compression test) is for the conditions of use: humidity and time reduce it,
and the safety factor `s` must cover that.

## Tags

packaging, stacking, box compression, warehouse

## Summary

- Contents: stacking boxes
- Results: **the bottom box holds the stack**; one more box would be too many

## Field

ANZSRC 2020 `401411`
-/

@[expose] public section

namespace Englib

namespace Packaging

/-- Highest stack: `1 + ⌊bct / (s w)⌋` for a strength `bct` and a safety factor `s`. -/
def maxStack (bct s w : ℚ) : ℕ := ⌊bct / (s * w)⌋₊ + 1


/-- The checker's `maxStackQ` (over `ℚ`, in `Defs`, written by hand) is `maxStack`. -/
theorem maxStackQ_eq (bct s w : ℚ) : maxStackQ bct s w = maxStack bct s w := rfl

/-- **The bottom box holds the stack.** -/
theorem maxStack_safe {bct s w : ℚ} (hb : 0 ≤ bct) (hs : 0 < s) (hw : 0 < w) :
    s * bottomLoad (maxStack bct s w) w ≤ bct := by
  have hsw : 0 < s * w := mul_pos hs hw
  have h := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hb hsw.le)) hsw.le
  rw [div_mul_cancel₀ _ hsw.ne'] at h
  unfold maxStack bottomLoad
  push_cast
  linarith

/-- One more box would be too many. -/
theorem maxStack_max {bct s w : ℚ} (hs : 0 < s) (hw : 0 < w) :
    bct < s * bottomLoad (maxStack bct s w + 1) w := by
  have hsw : 0 < s * w := mul_pos hs hw
  have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (bct / (s * w))) hsw
  rw [div_mul_cancel₀ _ hsw.ne'] at h
  unfold maxStack bottomLoad
  push_cast
  linarith

end Packaging

end Englib
