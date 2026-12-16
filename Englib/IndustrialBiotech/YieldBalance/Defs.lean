/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Biomass yield balance: definitions

The definitions of `Englib.IndustrialBiotech.YieldBalance` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `310602`
-/

@[expose] public section

namespace Englib

namespace YieldBalance

/-- Biomass (g/L): initial `X₀`, yield `Y` (g/g), substrate from `S₀` to `S` (g/L).
Over `Rat`, the model's `biomass` (`biomassQ_eq`). -/
def biomassQ (X₀ Y S₀ S : Rat) : Rat := X₀ + Y * (S₀ - S)

end YieldBalance

end Englib
