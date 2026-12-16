/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Recycling rate: definitions

The definitions of `Englib.Environmental.Recycling` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401106`
-/

@[expose] public section

namespace Englib

namespace Recycling

/-- Recycling rate `r / g`. Over `Rat`, the model's `rate` (`rateQ_eq`). -/
def rateQ (r g : Rat) : Rat := r / g

end Recycling

end Englib
