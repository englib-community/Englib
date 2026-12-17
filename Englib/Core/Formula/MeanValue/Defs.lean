/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula.Slope.Defs

/-!
# Tighter ranges from slopes (the mean-value form): definitions

The definitions of `Englib.Core.Formula.MeanValue` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Formula

/-- The middle of a range. -/
def mid (I : Interval Rat) : Rat := (I.lo + I.hi) / 2

end Formula

end Englib
