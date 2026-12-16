/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Operating ranges: is each part rated for where it is used?: definitions

The definitions of `Englib.Practice.OperatingRange` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.OperatingRange

/-- A range of values, from `lo` to `hi`. -/
structure Range where
  /-- Lowest value. -/
  lo : Rat
  /-- Highest value. -/
  hi : Rat
  deriving DecidableEq, Repr

namespace Range

/-- `x` is in the range. -/
def Mem (r : Range) (x : Rat) : Prop := r.lo ≤ x ∧ x ≤ r.hi

/-- The rated range `r` contains the environment range `e`. -/
def Covers (r e : Range) : Prop := r.lo ≤ e.lo ∧ e.hi ≤ r.hi

instance (r e : Range) : Decidable (r.Covers e) := by unfold Covers; infer_instance

end Range

end Englib.OperatingRange
