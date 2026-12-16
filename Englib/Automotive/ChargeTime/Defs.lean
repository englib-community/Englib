/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Charging time: definitions

The definitions of `Englib.Automotive.ChargeTime` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400205`
-/

@[expose] public section

namespace Englib

namespace ChargeTime

/-- Time (h): energy `E` (kWh), power `P` (kW), efficiency `η`.
Over `Rat`, the model's `time` (`timeQ_eq`). -/
def timeQ (E P η : Rat) : Rat := E / (P * η)

end ChargeTime

end Englib
