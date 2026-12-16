/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Interpolating heights: definitions

The definitions of `Englib.Geomatic.Contour` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401302`
-/

@[expose] public section

namespace Englib

namespace Contour

/-- Height `z₁ + (z₂ − z₁) t` at the fraction `t` of the way.
Over `Rat`, the model's `height` (`heightQ_eq`). -/
def heightQ (z₁ z₂ t : Rat) : Rat := z₁ + (z₂ - z₁) * t

end Contour

end Englib
