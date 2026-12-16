/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Wheelchair ramps: definitions

The definitions of `Englib.Biomedical.Ramp` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400310`
-/

@[expose] public section

namespace Englib

namespace Ramp

/-- Shortest run (m) for the rise `h` (m) and the largest slope `s`.
Over `Rat`, the model's `minRun` (`minRunQ_eq`). -/
def minRunQ (h s : Rat) : Rat := h / s

end Ramp

end Englib
