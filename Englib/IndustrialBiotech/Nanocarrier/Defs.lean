/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Drug loading of nanocarriers: definitions

The definitions of `Englib.IndustrialBiotech.Nanocarrier` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `310607`
-/

@[expose] public section

namespace Englib

namespace Nanocarrier

/-- Encapsulation efficiency. Over `Rat`, the model's `efficiency` (`efficiencyQ_eq`). -/
def efficiencyQ (d a : Rat) : Rat := d / a

/-- Loading content. Over `Rat`, the model's `content` (`contentQ_eq`). -/
def contentQ (d c : Rat) : Rat := d / (d + c)

end Nanocarrier

end Englib
