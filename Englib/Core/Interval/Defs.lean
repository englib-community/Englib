/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Interval arithmetic: definitions

The definitions of `Englib.Core.Interval` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section
universe u

namespace Englib

/-- A closed interval `[lo, hi]` (it is empty when `hi < lo`). -/
structure Interval (F : Type u) where
  /-- Lower end. -/
  lo : F
  /-- Upper end. -/
  hi : F
  deriving Repr

end Englib

namespace Englib

namespace Interval

/-- `x` lies in `I`. Over `Rat`, the model's `Mem` (`MemQ_eq`). -/
def MemQ (x : Rat) (I : Interval Rat) : Prop := I.lo ≤ x ∧ x ≤ I.hi

instance (x : Rat) (I : Interval Rat) : Decidable (MemQ x I) := by
  unfold MemQ
  infer_instance

/-- The interval `[c, c]`. Over `Rat`, the model's `const` (`constQ_eq`). -/
def constQ (c : Rat) : Interval Rat := ⟨c, c⟩

/-- Sum `[a + c, b + d]`. Over `Rat`, the model's `add` (`addQ_eq`). -/
def addQ (I J : Interval Rat) : Interval Rat := ⟨I.lo + J.lo, I.hi + J.hi⟩

/-- Negation `[−b, −a]`. Over `Rat`, the model's `neg` (`negQ_eq`). -/
def negQ (I : Interval Rat) : Interval Rat := ⟨-I.hi, -I.lo⟩

/-- Difference `[a − d, b − c]`. Over `Rat`, the model's `sub` (`subQ_eq`). -/
def subQ (I J : Interval Rat) : Interval Rat := ⟨I.lo - J.hi, I.hi - J.lo⟩

/-- Product: from the smallest to the largest of the four products of ends.
Over `Rat`, the model's `mul` (`mulQ_eq`). -/
def mulQ (I J : Interval Rat) : Interval Rat :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
    max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))⟩

/-- Reciprocal `[1 / b, 1 / a]` (for an interval of positive numbers).
Over `Rat`, the model's `inv` (`invQ_eq`). -/
def invQ (I : Interval Rat) : Interval Rat := ⟨1 / I.hi, 1 / I.lo⟩

/-- Quotient `I × (1 / J)`. Over `Rat`, the model's `div` (`divQ_eq`). -/
def divQ (I J : Interval Rat) : Interval Rat := mulQ I (invQ J)

end Interval

end Englib
