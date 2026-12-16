/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Following the cost of a project: definitions

The definitions of `Englib.Building.EarnedValue` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `330202`
-/

@[expose] public section

namespace Englib

namespace EarnedValue

/-- Cost at the end: budget `B`, worth of the work done `V`, what it cost `C`.
Over `Rat`, the model's `estimate` (`estimateQ_eq`). -/
def estimateQ (B V C : Rat) : Rat := B * C / V

end EarnedValue

end Englib
