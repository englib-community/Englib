/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Range on the fuel carried: definitions

The definitions of `Englib.Maritime.Endurance` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401501`
-/

@[expose] public section

namespace Englib

namespace Endurance

/-- Range (nmi): speed `v` (kn), fuel `F` (t), consumption `c` (t/h).
Over `Rat`, the model's `range` (`rangeQ_eq`). -/
def rangeQ (v F c : Rat) : Rat := v * F / c

end Endurance

end Englib
