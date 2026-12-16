/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Is cutting emissions worth it at a carbon price: definitions

The definitions of `Englib.Finance.CarbonPrice` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `350201`
-/

@[expose] public section

namespace Englib

namespace CarbonPrice

/-- Cost per tonne avoided. Over `Rat`, the model's `abatementCost` (`abatementCostQ_eq`). -/
def abatementCostQ (C t : Rat) : Rat := C / t

/-- Net gain at the price `p`. Over `Rat`, the model's `net` (`netQ_eq`). -/
def netQ (p t C : Rat) : Rat := p * t - C

end CarbonPrice

end Englib
