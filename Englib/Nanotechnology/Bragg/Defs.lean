/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Bragg mirrors: definitions

The definitions of `Englib.Nanotechnology.Bragg` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401809`
-/

@[expose] public section

namespace Englib

namespace Bragg

/-- Thickness of a quarter-wave layer. Over `Rat`, the model's `thickness` (`thicknessQ_eq`). -/
def thicknessQ (w n : Rat) : Rat := w / (4 * n)

end Bragg

end Englib
