/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Endowment spending: definitions

The definitions of `Englib.Finance.Endowment` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `350209`
-/

@[expose] public section

namespace Englib

namespace Endowment

/-- Value after one year. Over `Rat`, the model's `next` (`nextQ_eq`). -/
def nextQ (V g s : Rat) : Rat := V * ((1 + g) * (1 - s))

end Endowment

end Englib
