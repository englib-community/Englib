/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Nyquist rate: definitions

The definitions of `Englib.Communications.Nyquist` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400602`
-/

@[expose] public section

namespace Englib

namespace Nyquist

/-- Highest bit rate `2 B k` (bit/s). Over `Rat`, the model's `rate` (`rateQ_eq`). -/
def rateQ (B : Rat) (k : Nat) : Rat := 2 * B * k

end Nyquist

end Englib
