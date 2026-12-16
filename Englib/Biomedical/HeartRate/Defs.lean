/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Heart rate from beat intervals: definitions

The definitions of `Englib.Biomedical.HeartRate` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400305`
-/

@[expose] public section

namespace Englib

namespace HeartRate

/-- Heart rate (beats per minute) for an interval `RR` (s) between beats.
Over `Rat`, the model's `rate` (`rateQ_eq`). -/
def rateQ (RR : Rat) : Rat := 60 / RR

end HeartRate

end Englib
