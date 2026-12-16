/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Risk contingency: definitions

The definitions of `Englib.Practice.Contingency` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib

namespace Contingency

/-- Expected cost `∑ pᵢ cᵢ`. Over `Rat`, the model's `expected` (`expectedQ_eq`). -/
def expectedQ {n : Nat} (p c : Fin n → Rat) : Rat := (List.ofFn fun i => p i * c i).sum

end Contingency

end Englib
