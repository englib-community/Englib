/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Echo time of a room (Sabine): definitions

The definitions of `Englib.Building.Reverberation` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `330299`
-/

@[expose] public section

namespace Englib

namespace Reverberation

/-- Sabine's constant (s/m), at room temperature. -/
def sabine : Rat := 161 / 1000

end Reverberation

end Englib

namespace Englib

namespace Reverberation

/-- Reverberation time (s): constant `k`, volume `V` (m³), absorption `A` (m²).
Over `Rat`, the model's `time` (`timeQ_eq`). -/
def timeQ (k V A : Rat) : Rat := k * V / A

/-- Total absorption (m²), `∑ i, α i * S i`, over `Rat`: the model's `absorption`
(`absorptionQ_eq`); written by hand. -/
def absorptionQ {n : Nat} (α S : Fin n → Rat) : Rat := (List.ofFn fun i => α i * S i).sum

end Reverberation

end Englib
