/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Chemical.Sludge.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Activated sludge

The biomass `X` in an aeration tank of volume `V` eats the pollution `S₀` of a flow `Q`. Some sludge
is taken out each day (flow `Qw`, concentration `Xw`).

## Main definitions

* `Sludge.sludgeAge`: `V X / (Qw Xw)` (days).
* `Sludge.foodToMass`: `Q S₀ / (V X)` (per day).
* `Sludge.wasteFlow`: waste flow for a chosen sludge age.

## Main statements

* `Sludge.sludgeAge_wasteFlow`: **that waste flow gives the chosen sludge age**.
* `Sludge.foodToMass_volume`: twice the tank, half the load.

## Implementation notes

Sludge leaving with the treated water is neglected; design values (age, load) are the engineer's.

## Tags

activated sludge, sludge age, SRT, F/M, wastewater

## Summary

- Contents: activated sludge tanks
- Results: the waste flow sets the sludge age; twice the tank, half the load

## Field

ANZSRC 2020 `400410`
-/

@[expose] public section

namespace Englib

namespace Sludge

variable {K : Type} [Field K]

/-- Sludge age (days): tank `V` (m³), biomass `X` (kg/m³), waste flow `Qw` (m³/day) at `Xw`
(kg/m³). -/
def sludgeAge (V X Qw Xw : K) : K := V * X / (Qw * Xw)

/-- The checker's `sludgeAgeQ` (over `ℚ`, in `Defs`) is `sludgeAge`. -/
theorem sludgeAgeQ_eq (V X Qw Xw : ℚ) :
    sludgeAgeQ V X Qw Xw = sludgeAge V X Qw Xw := rfl

/-- Food-to-microorganism ratio (1/day): flow `Q` (m³/day), pollution `S₀` (kg/m³). -/
def foodToMass (Q S₀ V X : K) : K := Q * S₀ / (V * X)

/-- The checker's `foodToMassQ` (over `ℚ`, in `Defs`) is `foodToMass`. -/
theorem foodToMassQ_eq (Q S₀ V X : ℚ) :
    foodToMassQ Q S₀ V X = foodToMass Q S₀ V X := rfl

/-- Waste flow (m³/day) for a sludge age `θ`. -/
def wasteFlow (V X θ Xw : K) : K := V * X / (θ * Xw)

/-- The checker's `wasteFlowQ` (over `ℚ`, in `Defs`) is `wasteFlow`. -/
theorem wasteFlowQ_eq (V X θ Xw : ℚ) :
    wasteFlowQ V X θ Xw = wasteFlow V X θ Xw := rfl

/-- **That waste flow gives the chosen sludge age.** -/
theorem sludgeAge_wasteFlow {V X θ Xw : K} (hV : V ≠ 0) (hX : X ≠ 0) (hθ : θ ≠ 0) (hw : Xw ≠ 0) :
    sludgeAge V X (wasteFlow V X θ Xw) Xw = θ := by
  unfold sludgeAge wasteFlow
  field_simp

/-- Twice the tank, half the load. -/
theorem foodToMass_volume (Q S₀ V X : K) : foodToMass Q S₀ (2 * V) X = foodToMass Q S₀ V X / 2 := by
  unfold foodToMass
  ring

end Sludge

end Englib
