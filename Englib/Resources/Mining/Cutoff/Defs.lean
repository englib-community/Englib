/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Cut-off grade: definitions

The definitions of `Englib.Resources.Mining.Cutoff` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401905`
-/

@[expose] public section

namespace Englib

namespace Cutoff

/-- Break-even grade: cost `C` per tonne, price `P` per unit of metal, recovery `r`.
Over `Rat`, the model's `cutoff` (`cutoffQ_eq`). -/
def cutoffQ (C P r : Rat) : Rat := C / (P * r)

/-- Profit per tonne of a grade `g`. Over `Rat`, the model's `profit` (`profitQ_eq`). -/
def profitQ (C P r g : Rat) : Rat := P * r * g - C

/-- Rock moved: ore `O` and waste `σ O` for a stripping ratio `σ`.
Over `Rat`, the model's `rock` (`rockQ_eq`). -/
def rockQ (O σ : Rat) : Rat := O * (1 + σ)

end Cutoff

end Englib
