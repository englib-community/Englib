/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Natural frequencies kept out of bands: definitions

The definitions of `Englib.Core.Modes` (see there for what they mean), without its theorems, so that
the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Modes

variable {n : Nat}

/-- The lower bound used for `π`, as a fraction. -/
def piLo : Rat := 3141592 / 1000000

/-- The upper bound used for `π`, as a fraction. -/
def piHi : Rat := 3141593 / 1000000

end Modes

end Englib

