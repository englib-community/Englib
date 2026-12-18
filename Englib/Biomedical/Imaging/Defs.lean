/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Medical imaging: definitions

The definitions of `Englib.Biomedical.Imaging` that the checker runs (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400304`
-/

@[expose] public section

namespace Englib

namespace Imaging

/-- Share of the energy sent back at the border of materials of impedance `y` and `z`. Over
`Rat`, the model's `echo` (`echoQ_eq`); written by hand. -/
def echoQ (y z : Rat) : Rat := ((z - y) / (z + y)) ^ 2

end Imaging

end Englib
