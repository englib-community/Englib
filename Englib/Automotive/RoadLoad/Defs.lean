/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Road load: definitions

The definitions of `Englib.Automotive.RoadLoad` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400205`
-/

@[expose] public section

namespace Englib

namespace RoadLoad

/-- Road load `f m g + q v²` (N): rolling coefficient `f`, mass `m`, gravity `g`, drag `q`.
Over `Rat`, the model's `load` (`loadQ_eq`). -/
def loadQ (f m g q v : Rat) : Rat := f * m * g + q * v ^ 2

/-- Power at the wheels `load × v` (W). Over `Rat`, the model's `power` (`powerQ_eq`). -/
def powerQ (f m g q v : Rat) : Rat := loadQ f m g q v * v

end RoadLoad

end Englib
