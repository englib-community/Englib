/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Savings with compound interest: definitions

The definitions of `Englib.Finance.Savings` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `350205`
-/

@[expose] public section

namespace Englib

namespace Savings

/-- Compound growth. Over `Rat`, the model's `compound` (`compoundQ_eq`). -/
def compoundQ (P r : Rat) (n : Nat) : Rat := P * (1 + r) ^ n

/-- Simple growth. Over `Rat`, the model's `simple` (`simpleQ_eq`). -/
def simpleQ (P r : Rat) (n : Nat) : Rat := P * (1 + n * r)

end Savings

end Englib
