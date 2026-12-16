/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Climbing a grade: definitions

The definitions of `Englib.Automotive.Grade` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400299`
-/

@[expose] public section

namespace Englib

namespace Grade

/-- Force to climb the grade `s`: `m g (f + s)` (N).
Over `Rat`, the model's `force` (`forceQ_eq`). -/
def forceQ (m g f s : Rat) : Rat := m * g * (f + s)

end Grade

end Englib
