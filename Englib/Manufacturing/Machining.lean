/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Manufacturing.Machining.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Cutting metal

## Main definitions

* `Machining.cost`: cost of a part as a function of the cutting speed.

## Main statements

* `Machining.cost_le`: **best cutting speed** (Taylor).

## Implementation notes

Tool life `C / v ^ (k + 1)` with a whole number `k`; other costs do not depend on the speed.

## Tags

machining, tool life, Taylor

## Summary

- Contents: cutting metal
- Results: **best speed**

## Field

ANZSRC 2020 `401406`
-/

@[expose] public section

namespace Englib

namespace Machining

/-- Cost of a part at the speed `v`: machine time `a / v` and tools `b v ^ k`. -/
def cost {K : Type} [Field K] (a b : K) (k : ℕ) (v : K) : K := a / v + b * v ^ k

/-- The checker's `costQ` (over `ℚ`, in `Defs`, written by hand) is `cost`. -/
theorem costQ_eq (a b : ℚ) (k : ℕ) (v : ℚ) : costQ a b k v = cost a b k v := rfl

/-- **Best cutting speed** `w`: the one with `k b w ^ (k + 1) = a`. -/
theorem cost_le {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b v w : K} {k : ℕ}
    (hb : 0 ≤ b) (hv : 0 < v) (hw : 0 < w) (h : k * b * w ^ (k + 1) = a) :
    cost a b k w ≤ cost a b k v := by
  have hx : -2 ≤ v / w - 1 := by
    have : 0 < v / w := by positivity
    linarith
  have ber := one_add_mul_le_pow hx (k + 1)
  rw [add_sub_cancel, div_pow, le_div_iff₀ (by positivity)] at ber
  push_cast at ber
  have e : cost a b k v - cost a b k w =
      b / v * (v ^ (k + 1) - (1 + (k + 1) * (v / w - 1)) * w ^ (k + 1)) := by
    unfold cost
    rw [← h]
    field_simp
    ring
  have : 0 ≤ b / v * (v ^ (k + 1) - (1 + (k + 1) * (v / w - 1)) * w ^ (k + 1)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ber)
  linarith

end Machining

end Englib
