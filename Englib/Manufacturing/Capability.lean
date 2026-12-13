/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Field.Rat

/-!
# Machine capability: can this machine make this part?

A machine or process has limits: the longest sheet a press brake bends, the smallest inside
bend radius, the hole sizes a drill makes, the finest tolerance grade a lathe holds. A part
assigned to it needs values within those limits.

## Main definitions

* `Capability.Need`: one value a part needs, with the machine's lower and upper limit for it
  (either may be absent).
* `Capability.Within`: the value is within the limits.
* `Capability.Check`: every need is within its limits.

## Main statements

* `Capability.within`: **every value a part needs is within its machine's limits.**

## Implementation notes

The limits are data from the machine's maker or the shop; no machine is built in. A tolerance
grade is a number where lower is finer (IT6 is finer than IT9), so a machine's finest grade is a
lower limit.

## Tags

manufacturing, machine capability, process capability, design for manufacture

## Summary

- Contents: can this machine make this part?
- Results: **every value a part needs is within its machine's limits**

## Field

ANZSRC 2020 `401405`
-/

@[expose] public section

namespace Englib.Capability

/-- One value a part needs, with the machine's limits for it. -/
structure Need where
  /-- The value the part needs. -/
  value : ℚ
  /-- The machine's lower limit, if any. -/
  lo : Option ℚ
  /-- The machine's upper limit, if any. -/
  hi : Option ℚ
  deriving DecidableEq, Repr

/-- The value is within the limits. -/
def Within (x : Need) : Prop := (∀ l ∈ x.lo, l ≤ x.value) ∧ ∀ h ∈ x.hi, x.value ≤ h

instance (x : Need) : Decidable (Within x) := by unfold Within; infer_instance

/-- **The exact check**: every need is within its limits. -/
def Check (ns : Array Need) : Prop := ∀ x ∈ ns.toList, Within x

instance (ns : Array Need) : Decidable (Check ns) := by unfold Check; infer_instance

/-- **Every value a part needs is within its machine's limits.** -/
theorem within {ns : Array Need} (h : Check ns) {x : Need} (hx : x ∈ ns) :
    (∀ l ∈ x.lo, l ≤ x.value) ∧ ∀ u ∈ x.hi, x.value ≤ u :=
  h x (Array.mem_toList_iff.2 hx)

end Englib.Capability
