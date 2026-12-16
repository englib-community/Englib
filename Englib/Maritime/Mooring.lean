/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Maritime.Mooring.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Wind load on a moored ship

Wind of speed `v` on the area `A` with the drag coefficient `C` pushes with
`C ρ A v² / 2` (air density `ρ`). A lighter wind never pushes harder.

## Main definitions

* `Mooring.windLoad`.

## Main statements

* `Mooring.windLoad_mono`: **a stronger wind pushes harder**.

## Implementation notes

Steady wind and one coefficient; gusts, current and waves add their own loads, and the line
capacities come from the mooring design.

## Tags

mooring, wind load, drag, ocean engineering

## Summary

- Contents: wind force on a moored ship
- Results: **a stronger wind pushes harder**

## Field

ANZSRC 2020 `401503`
-/

@[expose] public section

namespace Englib

namespace Mooring

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Force (N): coefficient `C`, air density `ρ` (kg/m³), area `A` (m²), wind `v` (m/s). -/
def windLoad (C ρ A v : K) : K := C * ρ * A * v ^ 2 / 2

/-- The checker's `windLoadQ` (over `ℚ`, in `Defs`) is `windLoad`. -/
theorem windLoadQ_eq (C ρ A v : ℚ) :
    windLoadQ C ρ A v = windLoad C ρ A v := rfl

/-- **A stronger wind pushes harder.** -/
theorem windLoad_mono {C ρ A v v' : K} (hc : 0 ≤ C * ρ * A) (hv : 0 ≤ v) (h : v ≤ v') :
    windLoad C ρ A v ≤ windLoad C ρ A v' := by
  unfold windLoad
  have : v ^ 2 ≤ v' ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left this hc
  linarith

end Mooring

end Englib
