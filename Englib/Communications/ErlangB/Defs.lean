/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Blocked calls (Erlang B): definitions

The definitions of `Englib.Communications.ErlangB` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400699`
-/

@[expose] public section

namespace Englib

namespace ErlangB

/-- Blocking probability with `n` lines and a traffic `E`.
Over `Rat`, the model's `blocking` (`blockingQ_eq`). -/
def blockingQ (E : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => E * blockingQ E n / ((n : Rat) + 1 + E * blockingQ E n)

end ErlangB

end Englib
