/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Moving an axis from A to B: definitions

The definitions of `Englib.Control.MotionProfile` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400707`
-/

@[expose] public section

namespace Englib

namespace MotionProfile

/-- Distance (m): speed `v` (m/s), acceleration `a` (m/s²), cruise time `tc` (s).
Over `Rat`, the model's `distance` (`distanceQ_eq`). -/
def distanceQ (v a tc : Rat) : Rat := v ^ 2 / a + v * tc

/-- Total time (s). Over `Rat`, the model's `time` (`timeQ_eq`). -/
def timeQ (v a tc : Rat) : Rat := 2 * v / a + tc

/-- Cruise time to cover `d`. Over `Rat`, the model's `cruise` (`cruiseQ_eq`). -/
def cruiseQ (d v a : Rat) : Rat := d / v - v / a

end MotionProfile

end Englib
