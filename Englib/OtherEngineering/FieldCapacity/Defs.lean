/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Field capacity of a farm machine: definitions

The definitions of `Englib.OtherEngineering.FieldCapacity` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `409901`
-/

@[expose] public section

namespace Englib

namespace FieldCapacity

/-- Area rate (m²/h): width `w` (m), speed `v` (m/h), efficiency `e`.
Over `Rat`, the model's `rate` (`rateQ_eq`). -/
def rateQ (w v e : Rat) : Rat := w * v * e

end FieldCapacity

end Englib
