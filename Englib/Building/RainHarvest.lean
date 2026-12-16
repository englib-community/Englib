/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Building.RainHarvest.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rainwater harvesting

A roof of plan area `A` under the rainfall `R` (as a depth) collects `c A R`, with the runoff
coefficient `c` for the losses of the roof and the first flush. A larger roof collects more.

## Main definitions

* `RainHarvest.collected`.

## Main statements

* `RainHarvest.collected_mono`: **a larger roof collects more**.

## Implementation notes

Totals over a period only; whether a tank of a given size meets the demand month by month is
another check.

## Tags

rainwater harvesting, runoff coefficient, roof, water supply

## Summary

- Contents: rainwater collected by a roof
- Results: **a larger roof collects more**

## Field

ANZSRC 2020 `330206`
-/

@[expose] public section

namespace Englib

namespace RainHarvest

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Water collected (m³): runoff coefficient `c`, plan area `A` (m²), rainfall `R` (m). -/
def collected (c A R : K) : K := c * A * R

/-- The checker's `collectedQ` (over `ℚ`, in `Defs`) is `collected`. -/
theorem collectedQ_eq (c A R : ℚ) :
    collectedQ c A R = collected c A R := rfl

/-- **A larger roof collects more.** -/
theorem collected_mono {c A A' R : K} (hcR : 0 ≤ c * R) (h : A ≤ A') :
    collected c A R ≤ collected c A' R := by
  unfold collected
  nlinarith

end RainHarvest

end Englib
