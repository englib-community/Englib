/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Bill of quantities: definitions

The definitions of `Englib.Building.Quantities` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `330207`
-/

@[expose] public section

namespace Englib

namespace Quantities

/-- Bill to check. -/
structure Bill (n : Nat) where
  /-- Largest quantity of each item. -/
  quantity : Fin n → Rat
  /-- Largest price of each item. -/
  price : Fin n → Rat
  /-- Budget. -/
  budget : Rat

namespace Bill

variable {n : Nat} (c : Bill n)

variable {c}

end Bill

end Quantities

end Englib
