/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Batch fermenter productivity: definitions

The definitions of `Englib.IndustrialBiotech.Fermenter` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `310699`
-/

@[expose] public section

namespace Englib

namespace Fermenter

/-- Productivity (product per time). Over `Rat`, the model's `productivity` (`productivityQ_eq`). -/
def productivityQ (P t t₀ : Rat) : Rat := P / (t + t₀)

end Fermenter

end Englib
