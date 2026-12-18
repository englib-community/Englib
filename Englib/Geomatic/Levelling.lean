/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Geomatic.Levelling.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Closing a levelling loop

## Main definitions

* `Levelling.misclosure`: sum of the height steps of a loop; `Levelling.adjusted`: corrected steps.

## Main statements

* `Levelling.adjusted_closes`: **after correction, the loop closes exactly**.
* `Levelling.adjusted_of_closed`: a loop that closes is not changed.

## Implementation notes

The error is shared in proportion to the lengths of the legs. Whether the misclosure is small
enough is a rule of the survey, not checked here.

## Tags

levelling, misclosure, survey

## Summary

- Contents: closing a levelling loop
- Results: **the loop closes exactly**

## Field

ANZSRC 2020 `401306`
-/

@[expose] public section

open Finset

namespace Englib

namespace Levelling

variable {n : ℕ} {K : Type} [Field K]

/-- Sum of the measured height steps `d` around a loop: zero if there were no errors. -/
def misclosure (d : Fin n → K) : K := ∑ i, d i

/-- The checker's `misclosureQ` (over `ℚ`, in `Defs`) is `misclosure`. -/
theorem misclosureQ_eq (d : Fin n → ℚ) :
    misclosureQ d = misclosure d := by simp only [misclosureQ, misclosure, Fin.sum_ofFn]

/-- Step `i` corrected in proportion to the length `l i` of its leg. -/
def adjusted (d l : Fin n → K) (i : Fin n) : K := d i - misclosure d * l i / ∑ j, l j

/-- The checker's `adjustedQ` (over `ℚ`, in `Defs`) is `adjusted`. -/
theorem adjustedQ_eq (d l : Fin n → ℚ) (i : Fin n) :
    adjustedQ d l i = adjusted d l i :=
  by simp only [adjustedQ, adjusted, Englib.Levelling.misclosureQ_eq, Fin.sum_ofFn]

/-- **After correction, the loop closes exactly.** -/
theorem adjusted_closes (d l : Fin n → K) (hl : ∑ j, l j ≠ 0) :
    misclosure (adjusted d l) = 0 := by
  unfold adjusted
  unfold misclosure
  rw [sum_sub_distrib, ← sum_div, ← mul_sum, mul_div_assoc, div_self hl, mul_one, sub_self]

/-- A loop that closes is not changed. -/
theorem adjusted_of_closed {d : Fin n → K} (h : misclosure d = 0) (l : Fin n → K) :
    adjusted d l = d := by
  funext i
  rw [adjusted, h, zero_mul, zero_div, sub_zero]

end Levelling

end Englib
