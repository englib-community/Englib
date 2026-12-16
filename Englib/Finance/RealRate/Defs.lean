/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Real interest rates: definitions

The definitions of `Englib.Finance.RealRate` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `350202`
-/

@[expose] public section

namespace Englib

namespace RealRate

/-- Real rate: nominal rate `i`, inflation `π`. Over `Rat`, the model's `real` (`realQ_eq`). -/
def realQ (i π : Rat) : Rat := (i - π) / (1 + π)

end RealRate

end Englib
