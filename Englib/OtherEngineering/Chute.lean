/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.OtherEngineering.Chute.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Sliding on a chute

Bulk material on a chute inclined with the sine `s` and cosine `c` of its angle, with the wall
friction coefficient `μ`, accelerates at `g (s − μ c)`: it slides exactly when `μ c < s`.

## Main definitions

* `Chute.accel`.

## Main statements

* `Chute.slides_iff`: **it slides exactly when the friction is below the slope**.

## Implementation notes

A sliding block with Coulomb friction; cohesion, air drag and the material's own internal
friction change the flow of real bulk solids.

## Tags

chute, bulk solids, wall friction, granular flow

## Summary

- Contents: acceleration of material on a chute
- Results: **it slides exactly when the friction is below the slope**

## Field

ANZSRC 2020 `409903`
-/

@[expose] public section

namespace Englib

namespace Chute

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Acceleration down the chute (m/s²): gravity `g`, sine `s`, cosine `c`, friction `μ`. -/
def accel (g s c μ : K) : K := g * (s - μ * c)

/-- The checker's `accelQ` (over `ℚ`, in `Defs`) is `accel`. -/
theorem accelQ_eq (g s c μ : ℚ) :
    accelQ g s c μ = accel g s c μ := rfl

/-- **It slides exactly when the friction is below the slope.** -/
theorem slides_iff {g s c μ : K} (hg : 0 < g) : 0 < accel g s c μ ↔ μ * c < s := by
  unfold accel
  constructor
  · intro h
    have := (pos_iff_pos_of_mul_pos h).1 hg
    linarith
  · intro h
    exact mul_pos hg (by linarith)

end Chute

end Englib
