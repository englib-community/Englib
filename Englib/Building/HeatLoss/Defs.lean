/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Insulation and heat loss of buildings: definitions

The definitions of `Englib.Building.HeatLoss` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `330206`
-/

@[expose] public section

namespace Englib

namespace Building

section Field

/-- Heat through a wall: area, temperature difference, resistance.
Over `Rat`, the model's `loss` (`lossQ_eq`). -/
def lossQ (A dT R : Rat) : Rat := A * dT / R

/-- Temperature of the inside surface: room `Ti`, outside `To`, resistance `R` of the whole wall,
of which `ri` is the air at the inside surface.
Over `Rat`, the model's `surface` (`surfaceQ_eq`). -/
def surfaceQ (Ti To R ri : Rat) : Rat := Ti - ri / R * (Ti - To)

end Field

/-- A wall, roof, floor or window. -/
structure Wall where
  /-- Area. -/
  area : Rat
  /-- Resistance of the air at the inside surface. -/
  inside : Rat
  /-- Resistance of the air at the outside surface. -/
  outside : Rat
  /-- Layers: thickness and upper bound of the conductivity. -/
  layers : List (Rat × Rat)

namespace Wall

variable (w : Wall)

/-- Resistance of the whole wall. -/
def resistance : Rat := w.inside + (w.layers.map fun l => l.1 / l.2).sum + w.outside

/-- Physically meaningful data. -/
def Sound : Prop :=
  0 ≤ w.area ∧ 0 < w.inside ∧ 0 ≤ w.outside ∧ ∀ l ∈ w.layers, 0 ≤ l.1 ∧ 0 < l.2

instance decidableSound : Decidable w.Sound := by unfold Sound; infer_instance

end Wall

/-- A heated building. -/
structure House where
  /-- Room temperature. -/
  room : Rat
  /-- Coldest outside temperature. -/
  cold : Rat
  /-- Walls, roof, floor, windows. -/
  walls : List Wall
  /-- Loss per degree through joints and by air changes. -/
  extra : Rat
  /-- Power of the heating. -/
  heating : Rat
  /-- Lowest allowed temperature of an inside surface. -/
  dew : Rat

namespace House

variable (h : House)

/-- Loss at the outside temperature `t`. Over `Rat`, the model's `total` (`totalQ_eq`). -/
def totalQ (t : Rat) : Rat :=
  (h.walls.map fun w => lossQ w.area (h.room - t) w.resistance).sum + h.extra * (h.room - t)

/-- **Exact check**: heating and surfaces. Over `Rat`, the model's `Check` (`CheckQ_eq`). -/
def CheckQ : Prop :=
  h.cold ≤ h.room ∧ 0 ≤ h.extra ∧ (∀ w ∈ h.walls, w.Sound) ∧ h.totalQ h.cold ≤ h.heating ∧
    ∀ w ∈ h.walls, h.dew ≤ surfaceQ h.room h.cold w.resistance w.inside

instance decidableCheckQ : Decidable h.CheckQ := by unfold CheckQ; infer_instance

variable {h}

end House

end Building

end Englib
