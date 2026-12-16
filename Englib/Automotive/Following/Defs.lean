/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Keeping a safe gap: definitions

The definitions of `Englib.Automotive.Following` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400203`
-/

@[expose] public section

namespace Englib

namespace Following

/-- Stopping position (m): position `x`, speed `v` (m/s), reaction time `t` (s), deceleration `a`
(m/s²). Over `Rat`, the model's `stopAt` (`stopAtQ_eq`). -/
def stopAtQ (x v t a : Rat) : Rat := x + v * t + v ^ 2 / (2 * a)

end Following

end Englib
