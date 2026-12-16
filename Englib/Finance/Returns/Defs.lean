/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Compounding returns: definitions

The definitions of `Englib.Finance.Returns` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `350203`
-/

@[expose] public section

namespace Englib

namespace Returns

/-- Compounded return over two periods. Over `Rat`, the model's `compound` (`compoundQ_eq`). -/
def compoundQ (r₁ r₂ : Rat) : Rat := (1 + r₁) * (1 + r₂) - 1

end Returns

end Englib
