/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Repetition codes: definitions

The definitions of `Englib.Communications.Repetition` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400602`
-/

@[expose] public section

namespace Englib

namespace Repetition

/-- Error of majority decoding over three copies: two or three flipped.
Over `Rat`, the model's `error` (`errorQ_eq`). -/
def errorQ (p : Rat) : Rat := 3 * p ^ 2 * (1 - p) + p ^ 3

end Repetition

end Englib
