/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Bone adaptation (Frost's mechanostat): definitions

The definitions of `Englib.Biomedical.Mechanostat` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400307`
-/

@[expose] public section

namespace Englib

namespace Mechanostat

/-- Strain from the stress `σ` and the modulus `E`.
Over `Rat`, the model's `strain` (`strainQ_eq`). -/
def strainQ (σ E : Rat) : Rat := σ / E

/-- Zone of the strain `ε`: 0 below `lo` (bone lost), 1 up to `hi` (kept), 2 above (added).
Over `Rat`, the model's `zone` (`zoneQ_eq`). -/
def zoneQ (lo hi ε : Rat) : Nat := if ε < lo then 0 else if ε ≤ hi then 1 else 2

end Mechanostat

end Englib
