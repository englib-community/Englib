/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Break-even analysis: definitions

The definitions of `Englib.Finance.BreakEven` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `350299`
-/

@[expose] public section

namespace Englib

namespace BreakEven

/-- Profit. Over `Rat`, the model's `profit` (`profitQ_eq`). -/
def profitQ (q p v F : Rat) : Rat := q * (p - v) - F

/-- Break-even quantity. Over `Rat`, the model's `quantity` (`quantityQ_eq`). -/
def quantityQ (p v F : Rat) : Rat := F / (p - v)

end BreakEven

end Englib
