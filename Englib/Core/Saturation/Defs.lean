/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Saturation (hyperbolic) kinetics: definitions

The definitions of `Englib.Core.Saturation` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

/-- Saturating rate `a s / (K + s)`, with maximum `a` and half-saturation
constant `K`. Over `Rat`, the model's `saturation` (`saturationQ_eq`). -/
def saturationQ (a K s : Rat) : Rat := a * s / (K + s)

variable {a K s t : Rat}

end Englib
