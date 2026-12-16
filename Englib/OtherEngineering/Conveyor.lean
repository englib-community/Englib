/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.OtherEngineering.Conveyor.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Belt conveyor capacity

A belt carries bulk material (grain, sand, ore) of bulk density `ρ` (kg/m³) filling a cross-section
`A` (m²) at speed `v` (m/s). It moves `ρ A v` kg each second.

## Main definitions

* `Conveyor.flow`: mass flow `ρ A v` (kg/s).

## Main statements

* `Conveyor.enough_iff`: **at least `Q` exactly when `Q / (ρ A) ≤ v`**.
* `Conveyor.flow_mono`: a faster belt carries more.

## Implementation notes

The filled cross-section `A` is an input: it depends on the belt width, the troughing and the
surcharge angle of the material. No spillage or slip.

## Tags

conveyor, bulk material, granular flow

## Summary

- Contents: belt conveyor capacity
- Results: **a belt carries at least `Q` exactly when its speed is at least `Q / (ρ A)`**

## Field

ANZSRC 2020 `409903`
-/

@[expose] public section

namespace Englib

namespace Conveyor

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Mass flow `ρ A v` (kg/s): bulk density `ρ`, filled cross-section `A`, belt speed `v`. -/
def flow (ρ A v : K) : K := ρ * A * v

/-- The checker's `flowQ` (over `ℚ`, in `Defs`) is `flow`. -/
theorem flowQ_eq (ρ A v : ℚ) :
    flowQ ρ A v = flow ρ A v := rfl

/-- **The belt carries at least `Q` exactly when `Q / (ρ A) ≤ v`.** -/
theorem enough_iff {ρ A v Q : K} (hρ : 0 < ρ) (hA : 0 < A) :
    Q ≤ flow ρ A v ↔ Q / (ρ * A) ≤ v := by
  unfold flow
  rw [div_le_iff₀ (mul_pos hρ hA), mul_comm v]

/-- A faster belt carries more (for `ρ A ≥ 0`). -/
theorem flow_mono {ρ A v v' : K} (h : 0 ≤ ρ * A) (hv : v ≤ v') : flow ρ A v ≤ flow ρ A v' := by
  unfold flow
  exact mul_le_mul_of_nonneg_left hv h

end Conveyor

end Englib
