/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Measuring at the wrong temperature: definitions

The definitions of `Englib.Manufacturing.Precision` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401412`
-/

@[expose] public section

namespace Englib

namespace Precision

/-- Length read: the part grows by `1 + αp Δ`, the units of the scale by `1 + αs Δ`.
Over `Rat`, the model's `reading` (`readingQ_eq`). -/
def readingQ (L αp αs Δ : Rat) : Rat := L * (1 + αp * Δ) / (1 + αs * Δ)

end Precision

end Englib
