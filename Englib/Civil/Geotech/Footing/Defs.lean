/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# What the ground can carry, and how far it sinks: definitions

The definitions of `Englib.Civil.Geotech.Footing` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400502`
-/

@[expose] public section

namespace Englib

namespace Geotech

/-- A rectangular footing on layers of soil, in consistent units. -/
structure Footing (n : Nat) where
  /-- Width, in the direction of the moment. -/
  width : Rat
  /-- Length. -/
  length : Rat
  /-- Largest vertical load. -/
  load : Rat
  /-- Largest moment. -/
  moment : Rat
  /-- Largest allowed pressure. -/
  pressure : Rat
  /-- Thickness of each layer. -/
  thickness : Fin n → Rat
  /-- Lower bound of the stiffness of each layer (pressure per relative thinning). -/
  stiffness : Fin n → Rat
  /-- Largest allowed settlement. -/
  settlement : Rat

namespace Footing

variable {n : Nat} (f : Footing n)

/-- Area. -/
def area : Rat := f.width * f.length

/-- Physically meaningful data. -/
def Sound : Prop :=
  0 < f.width ∧ 0 < f.length ∧ 0 ≤ f.load ∧ 0 ≤ f.moment ∧
    ∀ i, 0 ≤ f.thickness i ∧ 0 < f.stiffness i

instance decidableSound : Decidable f.Sound := by unfold Sound; infer_instance

variable {f}

end Footing

end Geotech

end Englib

namespace Englib

namespace Geotech

section Pressure

/-- Pressure at the distance `y` from the middle of a footing of width `B` and area `A`, under a
load `N` with the moment `M` (pressure assumed linear).
Over `Rat`, the model's `linearPressure` (`linearPressureQ_eq`). -/
def linearPressureQ (N M A B y : Rat) : Rat := N / A + 12 * M * y / (A * B ^ 2)

/-- Largest pressure. Over `Rat`, the model's `peak` (`peakQ_eq`). -/
def peakQ (N M A B : Rat) : Rat := N / A + 6 * M / (A * B)

end Pressure

namespace Footing

variable {n : Nat} (f : Footing n)

/-- Largest pressure. -/
def top : Rat := peakQ f.load f.moment f.area f.width

/-- **Exact check**: middle third, pressure, settlement. The model's `Check`, with the sum over
the layers as a sum of a list (`CheckQ_eq`); written by hand. -/
def CheckQ : Prop :=
  f.Sound ∧ 6 * f.moment ≤ f.load * f.width ∧ f.top ≤ f.pressure ∧
    (List.ofFn fun i => f.thickness i * f.top / f.stiffness i).sum ≤ f.settlement

instance decidableCheckQ : Decidable f.CheckQ := by unfold CheckQ; infer_instance

end Footing

end Geotech

end Englib
