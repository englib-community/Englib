/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Clash detection in building models: definitions

The definitions of `Englib.Building.Clash` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `330204`
-/

@[expose] public section

namespace Englib

namespace Clash

/-- A box aligned with the axes. -/
structure Box (K : Type) where
  /-- Lowest corner. -/
  lo : Fin 3 → K
  /-- Highest corner. -/
  hi : Fin 3 → K

end Clash

end Englib

namespace Englib

namespace Clash

/-- The box test. Over `Rat`, the model's `Overlap` (`OverlapQ_eq`). -/
def OverlapQ (a b : Box Rat) : Prop := ∀ i, a.lo i ≤ b.hi i ∧ b.lo i ≤ a.hi i

instance (a b : Box Rat) : Decidable (OverlapQ a b) := by unfold OverlapQ; infer_instance

/-- A point in a box. Over `Rat`, the model's `Mem` (`MemQ_eq`). -/
def MemQ (p : Fin 3 → Rat) (a : Box Rat) : Prop := ∀ i, a.lo i ≤ p i ∧ p i ≤ a.hi i

end Clash

end Englib
