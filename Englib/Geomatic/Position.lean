/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Geomatic.Position.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finding a position from distances

## Main definitions

* `Position.IsAt`: distances to three known points.

## Main statements

* `Position.linear`: two distances give a straight line.
* `Position.unique`: **three points not in line fix the position**.
* `Position.mirror`: two points leave two possibilities.

## Implementation notes

Flat ground, exact distances. With measurement errors, use the tolerances of `Core.Uncertainty`.

## Tags

positioning, trilateration, surveying

## Summary

- Contents: position from distances
- Results: **three points fix it**

## Field

ANZSRC 2020 `401303`
-/

@[expose] public section

namespace Englib

namespace Position

variable {K : Type} [Field K]

/-- Squared distance from `(x, y)` to `(a, b)`. -/
def distSq (x y a b : K) : K := (x - a) ^ 2 + (y - b) ^ 2

/-- The checker's `distSqQ` (over `ℚ`, in `Defs`) is `distSq`. -/
theorem distSqQ_eq (x y a b : ℚ) :
    distSqQ x y a b = distSq x y a b := rfl

/-- **Two distances give a straight line**: the difference of their squares. -/
theorem linear (x y a b c d : K) : distSq x y a b - distSq x y c d =
    2 * (c - a) * x + 2 * (d - b) * y + (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) := by
  unfold distSq
  ring

/-- **Three known points that are not in line fix the position.** -/
theorem unique [NeZero (2 : K)] {x y x' y' a b c d e f : K}
    (h1 : distSq x y a b = distSq x' y' a b) (h2 : distSq x y c d = distSq x' y' c d)
    (h3 : distSq x y e f = distSq x' y' e f) (hl : (c - a) * (f - b) - (e - a) * (d - b) ≠ 0) :
    x = x' ∧ y = y' := by
  have two : (2 : K) ≠ 0 := NeZero.ne 2
  have p : (c - a) * (x - x') + (d - b) * (y - y') = 0 := by
    refine mul_left_cancel₀ two ?_
    linear_combination h1 - h2 + linear x' y' a b c d - linear x y a b c d
  have q : (e - a) * (x - x') + (f - b) * (y - y') = 0 := by
    refine mul_left_cancel₀ two ?_
    linear_combination h1 - h3 + linear x' y' a b e f - linear x y a b e f
  constructor
  · refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hl)
    linear_combination (f - b) * p - (d - b) * q
  · refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hl)
    linear_combination (c - a) * q - (e - a) * p

/-- **Two points leave two possibilities**: the mirror image has the same distances to points on the
axis. -/
theorem mirror (x y a : K) : distSq x (-y) a 0 = distSq x y a 0 := by
  unfold distSq
  ring

end Position

end Englib
