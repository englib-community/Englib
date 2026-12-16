/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Eclipse battery sizing: definitions

The definitions of `Englib.Aerospace.EclipseBattery` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400107`
-/

@[expose] public section

namespace Englib

namespace EclipseBattery

/-- Energy (Wh) the battery must hold: power `P` (W), eclipse `t` (h), depth of discharge `d`,
discharge efficiency `η`. Over `Rat`, the model's `needed` (`neededQ_eq`). -/
def neededQ (P t d η : Rat) : Rat := P * t / (d * η)

end EclipseBattery

end Englib
