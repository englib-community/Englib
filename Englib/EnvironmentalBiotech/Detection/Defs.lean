/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Limit of detection: definitions

The definitions of `Englib.EnvironmentalBiotech.Detection` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `410304`
-/

@[expose] public section

namespace Englib

namespace Detection

/-- Signal at the concentration `c`. Over `Rat`, the model's `signal` (`signalQ_eq`). -/
def signalQ (blank m c : Rat) : Rat := blank + m * c

/-- Limit of detection. Over `Rat`, the model's `limit` (`limitQ_eq`). -/
def limitQ (k σ m : Rat) : Rat := k * σ / m

end Detection

end Englib
