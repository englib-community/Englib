/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Carbon to nitrogen ratio of a compost blend: definitions

The definitions of `Englib.Environmental.CarbonNitrogen` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401106`
-/

@[expose] public section

namespace Englib

namespace CarbonNitrogen

/-- Ratio of the blend: masses `m₁`, `m₂`, carbon `c₁`, `c₂` and nitrogen `n₁`, `n₂` contents.
Over `Rat`, the model's `ratio` (`ratioQ_eq`). -/
def ratioQ (m₁ c₁ n₁ m₂ c₂ n₂ : Rat) : Rat := (m₁ * c₁ + m₂ * c₂) / (m₁ * n₁ + m₂ * n₂)

end CarbonNitrogen

end Englib
