/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula.Derivative.Defs

/-!
# Slopes of formulas: definitions

The definitions of `Englib.Core.Formula.Slope` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Formula

/-- Smallest segment slope of a table (a guess; it is checked). -/
def slopeMin : List (Rat × Rat) → Rat
  | [p, q] => Table.sl p q
  | p :: q :: rest => min (Table.sl p q) (slopeMin (q :: rest))
  | _ => 0

/-- Largest segment slope of a table (a guess; it is checked). -/
def slopeMax : List (Rat × Rat) → Rat
  | [p, q] => Table.sl p q
  | p :: q :: rest => max (Table.sl p q) (slopeMax (q :: rest))
  | _ => 0

/-- The range `S` is above 0 (`up`) or below 0 (not `up`). -/
def signOk (up : Bool) (S : Interval Rat) : Bool :=
  if up then decide (0 < S.lo) else decide (S.hi < 0)

end Formula

end Englib
