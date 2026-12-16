/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Static rollover threshold: definitions

The definitions of `Englib.Automotive.Rollover` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400204`
-/

@[expose] public section

namespace Englib

namespace Rollover

/-- Lateral acceleration (m/s²) at which the inner wheels lift: gravity `g`, track `t` (m), height
of the centre of mass `h` (m). Over `Rat`, the model's `threshold` (`thresholdQ_eq`). -/
def thresholdQ (g t h : Rat) : Rat := g * t / (2 * h)

end Rollover

end Englib
