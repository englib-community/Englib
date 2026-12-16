/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.IndustrialBiotech.YieldBalance.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Biomass yield balance

Cells growing on a substrate with the yield `Y` reach `X₀ + Y (S₀ − S)` when the substrate falls
from `S₀` to `S`: at most `X₀ + Y S₀` once it is used up.

## Main definitions

* `YieldBalance.biomass`.

## Main statements

* `YieldBalance.biomass_le`: **never more than all the substrate gives**.

## Implementation notes

A constant yield; maintenance, product formation and a second limiting nutrient lower it.

## Tags

yield coefficient, biomass, substrate, mass balance

## Summary

- Contents: biomass from the substrate used
- Results: **never more than all the substrate gives**

## Field

ANZSRC 2020 `310602`
-/

@[expose] public section

namespace Englib

namespace YieldBalance

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Biomass (g/L): initial `X₀`, yield `Y` (g/g), substrate from `S₀` to `S` (g/L). -/
def biomass (X₀ Y S₀ S : K) : K := X₀ + Y * (S₀ - S)

/-- The checker's `biomassQ` (over `ℚ`, in `Defs`) is `biomass`. -/
theorem biomassQ_eq (X₀ Y S₀ S : ℚ) :
    biomassQ X₀ Y S₀ S = biomass X₀ Y S₀ S := rfl

/-- **Never more than all the substrate gives.** -/
theorem biomass_le {X₀ Y S₀ S : K} (hY : 0 ≤ Y) (hS : 0 ≤ S) :
    biomass X₀ Y S₀ S ≤ biomass X₀ Y S₀ 0 := by
  unfold biomass
  nlinarith

end YieldBalance

end Englib
