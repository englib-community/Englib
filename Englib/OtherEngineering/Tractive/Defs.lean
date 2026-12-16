/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Drawbar power: definitions

The definitions of `Englib.OtherEngineering.Tractive` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `409901`
-/

@[expose] public section

namespace Englib

namespace Tractive

/-- Drawbar power (W): force `F` (N), speed `v` (m/s).
Over `Rat`, the model's `drawbar` (`drawbarQ_eq`). -/
def drawbarQ (F v : Rat) : Rat := F * v

/-- Engine power (W): tractive efficiency `η`. Over `Rat`, the model's `engine` (`engineQ_eq`). -/
def engineQ (F v η : Rat) : Rat := drawbarQ F v / η

end Tractive

end Englib
