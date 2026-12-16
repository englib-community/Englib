/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Overall equipment effectiveness: definitions

The definitions of `Englib.Manufacturing.OEE` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401499`
-/

@[expose] public section

namespace Englib

namespace OEE

/-- OEE from availability `a`, performance `p` and quality `q`.
Over `Rat`, the model's `oee` (`oeeQ_eq`). -/
def oeeQ (a p q : Rat) : Rat := a * p * q

end OEE

end Englib
