/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Blood flow: definitions

The definitions of `Englib.Biomedical.BloodFlow` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400306`
-/

@[expose] public section

namespace Englib

namespace Blood

/-- Cost per length of a vessel of radius `r`: pumping `a / r⁴` (laminar) and blood `b r²`.
Over `Rat`, the model's `cost` (`costQ_eq`). -/
def costQ (a b r : Rat) : Rat := a / r ^ 4 + b * r ^ 2

end Blood

end Englib
