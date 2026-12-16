/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Map scale: definitions

The definitions of `Englib.Geomatic.Scale` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401301`
-/

@[expose] public section

namespace Englib

namespace Scale

/-- Ground length `S a` of the map length `a`. Over `Rat`, the model's `ground` (`groundQ_eq`). -/
def groundQ (S a : Rat) : Rat := S * a

end Scale

end Englib
