/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Finding a position from distances: definitions

The definitions of `Englib.Geomatic.Position` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401303`
-/

@[expose] public section

namespace Englib

namespace Position

/-- Squared distance from `(x, y)` to `(a, b)`. Over `Rat`, the model's `distSq` (`distSqQ_eq`). -/
def distSqQ (x y a b : Rat) : Rat := (x - a) ^ 2 + (y - b) ^ 2

end Position

end Englib
