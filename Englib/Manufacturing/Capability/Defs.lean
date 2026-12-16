/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Machine capability: can this machine make this part?: definitions

The definitions of `Englib.Manufacturing.Capability` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401405`
-/

@[expose] public section

namespace Englib.Capability

/-- One value a part needs, with the machine's limits for it. -/
structure Need where
  /-- The value the part needs. -/
  value : Rat
  /-- The machine's lower limit, if any. -/
  lo : Option Rat
  /-- The machine's upper limit, if any. -/
  hi : Option Rat
  deriving DecidableEq, Repr

/-- The value is within the limits. -/
def Within (x : Need) : Prop := (∀ l ∈ x.lo, l ≤ x.value) ∧ ∀ h ∈ x.hi, x.value ≤ h

instance (x : Need) : Decidable (Within x) := by unfold Within; infer_instance

/-- **The exact check**: every need is within its limits. -/
def Check (ns : Array Need) : Prop := ∀ x ∈ ns.toList, Within x

instance (ns : Array Need) : Decidable (Check ns) := by unfold Check; infer_instance

end Englib.Capability
