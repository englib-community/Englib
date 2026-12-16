/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Crash pulse: definitions

The definitions of `Englib.Automotive.CrashPulse` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400204`
-/

@[expose] public section

namespace Englib

namespace CrashPulse

/-- Mean deceleration (m/s²): speed `v` (m/s), crush distance `s` (m).
Over `Rat`, the model's `deceleration` (`decelerationQ_eq`). -/
def decelerationQ (v s : Rat) : Rat := v ^ 2 / (2 * s)

end CrashPulse

end Englib
