/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Sprayer calibration: definitions

The definitions of `Englib.OtherEngineering.Sprayer` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `409901`
-/

@[expose] public section

namespace Englib

namespace Sprayer

/-- Application rate `q / (v w)` (m³/m²): flow `q` (m³/s), speed `v` (m/s), swath width `w` (m).
Over `Rat`, the model's `rate` (`rateQ_eq`). -/
def rateQ (q v w : Rat) : Rat := q / (v * w)

end Sprayer

end Englib
