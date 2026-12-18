/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Trig.Defs

/-!
# Exact bounds for `cos (π c)`: definitions

The definitions of `Englib.Core.Elementary.CosPi` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace TrigBounds

/-- A fraction below `cos (π c)`. Over `Rat`, the model's `cosPiLo` (`cosPiLoQ_eq`). -/
def cosPiLoQ (c : Rat) : Rat := cosLoQ (piLo * c) - (c).abs * (piHi - piLo)

/-- A fraction above `cos (π c)`. Over `Rat`, the model's `cosPiHi` (`cosPiHiQ_eq`). -/
def cosPiHiQ (c : Rat) : Rat := cosHiQ (piLo * c) + (c).abs * (piHi - piLo)

end TrigBounds

end Englib
