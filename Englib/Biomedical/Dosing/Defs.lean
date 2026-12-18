/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Biomedical.Pharmacokinetics.Defs

/-!
# Check of repeated doses: definitions

The definitions of `Englib.Biomedical.Dosing` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400306`
-/

@[expose] public section

namespace Englib

namespace Dosing

/-- Repeated doses. -/
structure Plan where
  /-- Rise of the concentration after one dose. -/
  dose : Rat
  /-- Smallest share kept until the next dose. -/
  keepLow : Rat
  /-- Largest share kept until the next dose. -/
  keepHigh : Rat
  /-- Number of doses after which the drug must work. -/
  after : Nat
  /-- Lowest concentration that works. -/
  low : Rat
  /-- Highest allowed concentration. -/
  high : Rat

namespace Plan

variable (c : Plan)

/-- The inputs are in their meaning. -/
def Sound : Prop := 0 ≤ c.dose ∧ 0 ≤ c.keepLow ∧ c.keepLow ≤ c.keepHigh ∧ c.keepHigh < 1

instance decidableSound : Decidable c.Sound := by unfold Sound; infer_instance

end Plan

end Dosing

end Englib

namespace Englib

namespace Dosing

namespace Plan

variable (c : Plan)

/-- **Exact check.** Over `Rat`, the model's `Check` (`CheckQ_eq`). -/
def CheckQ : Prop :=
  c.Sound ∧ c.dose / (1 - c.keepHigh) ≤ c.high ∧
    c.low ≤ c.keepLow * peakQ c.dose c.keepLow c.after

instance decidableCheckQ : Decidable c.CheckQ := by unfold CheckQ; infer_instance

end Plan

end Dosing

end Englib
