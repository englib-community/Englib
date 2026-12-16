/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Passage time: definitions

The definitions of `Englib.Maritime.Passage` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401599`
-/

@[expose] public section

namespace Englib

namespace Passage

/-- Passage time `d / (v + c)` (h). Over `Rat`, the model's `time` (`timeQ_eq`). -/
def timeQ (d v c : Rat) : Rat := d / (v + c)

end Passage

end Englib
