/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Film deposition: definitions

The definitions of `Englib.Nanotechnology.Deposition` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401805`
-/

@[expose] public section

namespace Englib

namespace Deposition

/-- Thickness (nm): rate `g` (nm/s), time `t` (s).
Over `Rat`, the model's `thickness` (`thicknessQ_eq`). -/
def thicknessQ (g t : Rat) : Rat := g * t

end Deposition

end Englib
