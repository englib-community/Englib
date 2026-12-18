/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Recovery through purification: definitions

The definitions of `Englib.IndustrialBiotech.Recovery` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `310602`
-/

@[expose] public section

namespace Englib

namespace Recovery

/-- Overall yield `∏ yᵢ`. Over `Rat`, the model's `overall` (`overallQ_eq`). -/
def overallQ {n : Nat} (y : Fin n → Rat) : Rat := (List.ofFn fun i => y i).prod

end Recovery

end Englib
