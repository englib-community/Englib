/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.ListChain.Defs

/-!
# Tables with linear interpolation: definitions

The definitions of `Englib.Core.Table` (see there for what they mean), without its theorems, so that
the checker runs them without Mathlib.
-/

@[expose] public section
universe u

namespace Englib

namespace Table

/-- The table covers `[a, b]`: its first `x` is at most `a`, its last `x` at least `b`. -/
def covers (pts : List (Rat × Rat)) (a b : Rat) : Bool :=
  match pts.head?, pts.getLast? with
  | some p, some q => decide (p.1 ≤ a ∧ b ≤ q.1)
  | _, _ => false

/-- Slope of the segment from `p` to `q`. -/
def sl (p q : Rat × Rat) : Rat := (q.2 - p.2) / (q.1 - p.1)

/-- Points sorted by strictly increasing `x`: `Table.Sorted` as a test over `Rat`, without
Mathlib (`Table.SortedQ_eq`). -/
def SortedQ (pts : List (Rat × Rat)) : Prop := isChainB (fun p q => decide (p.1 < q.1)) pts = true

instance (pts : List (Rat × Rat)) : Decidable (SortedQ pts) := by unfold SortedQ; infer_instance

end Table

end Englib

namespace Englib

namespace Table

/-- The line through `(x0, y0)` and `(x1, y1)`, at `t`.
Over `Rat`, the model's `seg` (`segQ_eq`). -/
def segQ (x0 y0 x1 y1 : Rat) (t : Rat) : Rat := y0 + (y1 - y0) * (t - x0) / (x1 - x0)

/-- Linear interpolation in the table at `t`. Over `Rat`, the model's `interp` (`interpQ_eq`). -/
def interpQ : List (Rat × Rat) → Rat → Rat
  | [], _ => 0
  | [p], _ => p.2
  | p :: q :: rest, t => if t ≤ q.1 then segQ p.1 p.2 q.1 q.2 t else interpQ (q :: rest) t

/-- Lowest interpolated value on `[a, b]`. Over `Rat`, the model's `rangeLo` (`rangeLoQ_eq`). -/
def rangeLoQ : List (Rat × Rat) → Rat → Rat → Rat
  | [], _, _ => 0
  | [p], _, _ => p.2
  | p :: q :: rest, a, b =>
    if b ≤ q.1 then min (segQ p.1 p.2 q.1 q.2 a) (segQ p.1 p.2 q.1 q.2 b)
    else if q.1 ≤ a then rangeLoQ (q :: rest) a b
    else min (min (segQ p.1 p.2 q.1 q.2 a) q.2) (rangeLoQ (q :: rest) q.1 b)

/-- Highest interpolated value on `[a, b]`. Over `Rat`, the model's `rangeHi` (`rangeHiQ_eq`). -/
def rangeHiQ : List (Rat × Rat) → Rat → Rat → Rat
  | [], _, _ => 0
  | [p], _, _ => p.2
  | p :: q :: rest, a, b =>
    if b ≤ q.1 then max (segQ p.1 p.2 q.1 q.2 a) (segQ p.1 p.2 q.1 q.2 b)
    else if q.1 ≤ a then rangeHiQ (q :: rest) a b
    else max (max (segQ p.1 p.2 q.1 q.2 a) q.2) (rangeHiQ (q :: rest) q.1 b)

/-- `Table.SlopesIn` as a test over `Rat`, without Mathlib (`Table.SlopesInQ_eq`). -/
def SlopesInQ (m M : Rat) (pts : List (Rat × Rat)) : Prop :=
  isChainB (fun p q => decide (m ≤ sl p q ∧ sl p q ≤ M)) pts = true

instance (m M : Rat) (pts : List (Rat × Rat)) : Decidable (SlopesInQ m M pts) := by
  unfold SlopesInQ; infer_instance

end Table

end Englib
