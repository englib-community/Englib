/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Single-server queues: definitions

The definitions of `Englib.Communications.Queue` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400604`
-/

@[expose] public section

namespace Englib

namespace Queue

/-- Mean time in the system: arrival rate `l`, service rate `m`.
Over `Rat`, the model's `delay` (`delayQ_eq`). -/
def delayQ (l m : Rat) : Rat := 1 / (m - l)

/-- Mean number in the system. Over `Rat`, the model's `number` (`numberQ_eq`). -/
def numberQ (l m : Rat) : Rat := (l / m) / (1 - l / m)

end Queue

end Englib
