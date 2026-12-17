/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula.MeanValue.Defs

/-!
# Measurement uncertainty, proved: definitions

The definitions of `Englib.Core.Formula.Uncertainty` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section
universe u

namespace Englib

namespace Uncertainty

/-- The largest size of a number in the interval: `max |lo| |hi|`.
Over `Rat`, the model's `absMax` (`absMaxQ_eq`). -/
def absMaxQ (S : Interval Rat) : Rat := max (S.lo).abs (S.hi).abs

end Uncertainty

end Englib
