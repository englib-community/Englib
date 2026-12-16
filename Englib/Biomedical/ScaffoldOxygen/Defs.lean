/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Oxygen inside a tissue scaffold: definitions

The definitions of `Englib.Biomedical.ScaffoldOxygen` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400311`
-/

@[expose] public section

namespace Englib

namespace ScaffoldOxygen

/-- Oxygen level at the depth `x`: surface level `C₀`, consumption `Q`, diffusivity `D`,
thickness `L`. Over `Rat`, the model's `level` (`levelQ_eq`). -/
def levelQ (C₀ Q D L x : Rat) : Rat := C₀ - Q * x * (2 * L - x) / (2 * D)

end ScaffoldOxygen

end Englib
