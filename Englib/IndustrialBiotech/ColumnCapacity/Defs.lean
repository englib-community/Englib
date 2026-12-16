/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Chromatography column capacity: definitions

The definitions of `Englib.IndustrialBiotech.ColumnCapacity` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `310602`
-/

@[expose] public section

namespace Englib

namespace ColumnCapacity

/-- Product bound (g): fraction `f` of the capacity used, capacity `q` (g/L), volume `V` (L).
Over `Rat`, the model's `load` (`loadQ_eq`). -/
def loadQ (f q V : Rat) : Rat := f * q * V

end ColumnCapacity

end Englib
