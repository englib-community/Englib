/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Gearing: definitions

The definitions of `Englib.Automotive.Gearing` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400299`
-/

@[expose] public section

namespace Englib

namespace Gearing

/-- Road speed `ω r / G` (m/s). Over `Rat`, the model's `speed` (`speedQ_eq`). -/
def speedQ (ω r G : Rat) : Rat := ω * r / G

/-- Tractive force `T G η / r` (N). Over `Rat`, the model's `force` (`forceQ_eq`). -/
def forceQ (T G η r : Rat) : Rat := T * G * η / r

end Gearing

end Englib
