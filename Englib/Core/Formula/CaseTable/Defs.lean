/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Interval.Defs

/-!
# Case tables: complete and disjoint, checked exactly: definitions

The definitions of `Englib.Core.Formula.CaseTable` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace CaseTable

/-- A range of input `input`: above `lower` and below `upper` when given; the flag says the end
is excluded (`<`) rather than included (`≤`). -/
structure Cond where
  /-- The input. -/
  input : Nat
  /-- The lower end, and whether it is excluded. -/
  lower : Option (Rat × Bool)
  /-- The upper end, and whether it is excluded. -/
  upper : Option (Rat × Bool)
  deriving Repr, Inhabited, DecidableEq

/-- `Above`, computed for an exact value. -/
def aboveQ (p : Rat × Bool) (v : Rat) : Bool := if p.2 then p.1 < v else p.1 ≤ v

/-- `Below`, computed for an exact value. -/
def belowQ (p : Rat × Bool) (v : Rat) : Bool := if p.2 then v < p.1 else v ≤ p.1

/-- `Applies`, computed at exact inputs given as a list (input `k` is `l[k]`, else `0`). -/
def appliesQ (cs : List Cond) (l : List Rat) : Bool :=
  cs.all fun c => (c.lower.all fun p => aboveQ p (l.getD c.input 0)) &&
    (c.upper.all fun p => belowQ p (l.getD c.input 0))

/-- The ends of the conditions on input `k`, with the ends of the box. -/
def ends (box : Array (Interval Rat)) (cases : List (List Cond)) (k : Nat) : List Rat :=
  (box.getD k ⟨0, 0⟩).lo :: (box.getD k ⟨0, 0⟩).hi ::
    (cases.flatten.filter (·.input == k)).flatMap fun c =>
      c.lower.toList.map (·.1) ++ c.upper.toList.map (·.1)

/-- The exact point lies in the box. -/
def inBoxQ (box : Array (Interval Rat)) (l : List Rat) : Bool :=
  (List.range box.size).all fun k =>
    (box.getD k ⟨0, 0⟩).lo ≤ l.getD k 0 && l.getD k 0 ≤ (box.getD k ⟨0, 0⟩).hi

/-- The list without repeats, keeping the last copy of each value (as Mathlib's `List.dedup`). -/
def dedupQ : List Rat → List Rat
  | [] => []
  | a :: l => if (dedupQ l).contains a then dedupQ l else a :: dedupQ l

/-- Every choice of one entry from each list (as Mathlib's `List.sections`). -/
def sectionsQ : List (List Rat) → List (List Rat)
  | [] => [[]]
  | l :: L => (sectionsQ L).flatMap fun s => l.map fun a => a :: s

/-- `reps` over `Rat`, without Mathlib (`repsQ_eq`). -/
def repsQ (E : List Rat) : List Rat := dedupQ (E ++ E.flatMap fun a => E.map fun b => (a + b) / 2)

/-- `grid` over `Rat`, without Mathlib (`gridQ_eq`). -/
def gridQ (box : Array (Interval Rat)) (cases : List (List Cond)) : List (List Rat) :=
  sectionsQ ((List.range box.size).map fun k => repsQ (ends box cases k))

/-- `count` over `Rat`, without Mathlib (`countQ_eq`). -/
def countQ (cases : List (List Cond)) (l : List Rat) : Nat :=
  ((List.finRange cases.length).filter fun i => appliesQ cases[i] l).length

end CaseTable

end Englib

namespace Englib

namespace CaseTable

/-- **The check**: every condition is on an input of the box, and exactly one case applies at
every point of the grid in the box. Over `Rat`, the model's `partitionOk` (`partitionOkQ_eq`). -/
def partitionOkQ (box : Array (Interval Rat)) (cases : List (List Cond)) : Bool :=
  (cases.all fun cs => cs.all fun c => c.input < box.size) &&
    (gridQ box cases).all fun l => !inBoxQ box l || countQ cases l == 1

end CaseTable

end Englib
