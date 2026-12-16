/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Cars in a curve: definitions

The definitions of `Englib.Automotive.Cornering` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400204`
-/

@[expose] public section

namespace Englib

namespace Cornering

/-- The tyres hold at the speed `v` in a curve of radius `r`: grip `μ`, gravity `g`.
Over `Rat`, the model's `Grips` (`GripsQ_eq`). -/
def GripsQ (μ g r v : Rat) : Prop := v ^ 2 ≤ μ * g * r

/-- The car does not tip: centre of mass at the height `h`, wheels `b` apart.
Over `Rat`, the model's `Upright` (`UprightQ_eq`). -/
def UprightQ (g r b h v : Rat) : Prop := v ^ 2 * h ≤ g * r * (b / 2)

end Cornering

end Englib
