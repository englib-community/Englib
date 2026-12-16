/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Cost indices: definitions

The definitions of `Englib.Building.CostIndex` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `330203`
-/

@[expose] public section

namespace Englib

namespace CostIndex

/-- Cost at the index `I₁`. Over `Rat`, the model's `update` (`updateQ_eq`). -/
def updateQ (C I₀ I₁ : Rat) : Rat := C * I₁ / I₀

end CostIndex

end Englib
