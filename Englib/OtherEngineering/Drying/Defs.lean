/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Grain drying: definitions

The definitions of `Englib.OtherEngineering.Drying` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `409901`
-/

@[expose] public section

namespace Englib

namespace Drying

/-- Mass after drying from moisture `w₁` to `w₂` (wet basis fractions): `m (1 − w₁) / (1 − w₂)`.
Over `Rat`, the model's `dried` (`driedQ_eq`). -/
def driedQ (m w₁ w₂ : Rat) : Rat := m * (1 - w₁) / (1 - w₂)

/-- Water removed: `m − dried m w₁ w₂`. Over `Rat`, the model's `removed` (`removedQ_eq`). -/
def removedQ (m w₁ w₂ : Rat) : Rat := m - driedQ m w₁ w₂

end Drying

end Englib
