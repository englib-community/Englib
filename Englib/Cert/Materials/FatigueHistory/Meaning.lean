/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.FatigueHistory
public import Englib.Materials.FatigueHistory

/-!
# What a verified `fatigue-history` certificate means

For every value of the stress for one unit of load in its range, every cycle of the rainflow count
is inside the curve, and Miner's sum over all repeats is within the limit.

## Main statements

* `Cert.VerifiedFatigueHistory.damage_le`: **the damage is within the limit, for every scale in its
  range**.
* `Cert.VerifiedFatigueHistory.inside`: every cycle is inside the curve, with its mean stress below
  the strength.
* `Cert.VerifiedFatigueHistory.cycles_ne_nil`: the history has at least a half cycle.
-/

@[expose] public section

namespace Englib.Cert.VerifiedFatigueHistory

open Englib.FatigueHistory

variable (V : VerifiedFatigueHistory) {a : ℝ}

/-- **The damage of all repeats, by the rainflow count and Miner's rule, is within the limit**, for
every stress `a` for one unit of load in its range. -/
theorem damage_le (h1 : (V.data.scaleLo : ℝ) ≤ a) (h2 : a ≤ V.data.scaleHi) :
    V.data.damage a ≤ V.data.limit := (Data.damage_le V.ok h1 h2).2

/-- Every cycle is inside the range of the curve, with its mean stress below the strength: the curve
says something about each. -/
theorem inside (h1 : (V.data.scaleLo : ℝ) ≤ a) (h2 : a ≤ V.data.scaleHi) : V.data.Inside a :=
  (Data.damage_le V.ok h1 h2).1

/-- The history has at least a half cycle: the claim is not empty. -/
theorem cycles_ne_nil (ha : 0 < a) : (V.data.cyclesAt a).2 ≠ [] := by
  rw [Data.cyclesAt_eq _ ha]
  simpa using V.changes

end Englib.Cert.VerifiedFatigueHistory
