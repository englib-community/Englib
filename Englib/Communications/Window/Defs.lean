/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Keeping a data link busy (sliding window): definitions

The definitions of `Englib.Communications.Window` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400602`
-/

@[expose] public section

namespace Englib

namespace Window

/-- Share of the time the link sends data.
Over `Rat`, the model's `utilization` (`utilizationQ_eq`). -/
def utilizationQ (W a : Rat) : Rat := min 1 (W / (1 + 2 * a))

end Window

end Englib
