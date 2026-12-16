/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Current loops (4–20 mA): definitions

The definitions of `Englib.Electronics.CurrentLoop` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400907`
-/

@[expose] public section

namespace Englib

namespace CurrentLoop

/-- Common live zero, mA. -/
def liveZero : Rat := 4

/-- Common full scale, mA. -/
def fullScale : Rat := 20

/-- Current (mA) sent for a value `x` on a range `x₀ … x₁`.
Over `Rat`, the model's `toCurrent` (`toCurrentQ_eq`). -/
def toCurrentQ (I₀ I₁ x₀ x₁ x : Rat) : Rat := I₀ + (x - x₀) / (x₁ - x₀) * (I₁ - I₀)

/-- Value read from a current `I`. Over `Rat`, the model's `toValue` (`toValueQ_eq`). -/
def toValueQ (I₀ I₁ x₀ x₁ I : Rat) : Rat := x₀ + (I - I₀) / (I₁ - I₀) * (x₁ - x₀)

/-- Largest loop resistance (kΩ, with mA and V): supply `Vs`, minimum transmitter voltage `Vmin`.
Over `Rat`, the model's `maxLoad` (`maxLoadQ_eq`). -/
def maxLoadQ (Vs Vmin I₁ : Rat) : Rat := (Vs - Vmin) / I₁

end CurrentLoop

end Englib
