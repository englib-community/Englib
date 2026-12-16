/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Moving coordinates between systems (2D Helmert): definitions

The definitions of `Englib.Geomatic.Helmert` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401399`
-/

@[expose] public section

namespace Englib

namespace Helmert

/-- The transformation. Over `Rat`, the model's `transform` (`transformQ_eq`). -/
def transformQ (p q tx ty : Rat) (u : Rat × Rat) : Rat × Rat :=
    (p * u.1 - q * u.2 + tx, q * u.1 + p * u.2 + ty)

/-- Squared distance. Over `Rat`, the model's `distSq` (`distSqQ_eq`). -/
def distSqQ (u v : Rat × Rat) : Rat := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

end Helmert

end Englib
