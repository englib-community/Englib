/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.ListChain.Defs
public import Englib.Core.Table.Defs

/-!
# Tables of two inputs: definitions

The definitions of `Englib.Core.Table.TwoInputs` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section
universe u

namespace Englib

namespace Table2

/-- A table of two inputs: rows `(y, points along x)`. -/
abbrev Rows := List (Rat × List (Rat × Rat))

/-- The table covers `[xa, xb] × [a, b]`: the rows cover `[a, b]` and every row covers
`[xa, xb]`. -/
def covers (rows : Rows) (xa xb a b : Rat) : Bool :=
  Table.covers (rows.map fun r => (r.1, 0)) a b && rows.all fun r => Table.covers r.2 xa xb

/-- Rows sorted by strictly increasing key, each with sorted points: `Table2.Sorted` as a test over
`Rat`, without Mathlib (`Table2.SortedQ_eq`). -/
def SortedQ (rows : Rows) : Prop :=
  isChainB (fun p q => decide (p.1 < q.1)) rows = true ∧ ∀ r ∈ rows, Table.SortedQ r.2

instance (rows : Rows) : Decidable (SortedQ rows) := by unfold SortedQ; infer_instance

end Table2

end Englib






namespace Englib

namespace Table2

/-- The straight line from `u` at `y0` to `v` at `y1`, at `t`.
Over `Rat`, the model's `blend` (`blendQ_eq`). -/
def blendQ (u v : Rat) (y0 y1 : Rat) (t : Rat) : Rat := u + (v - u) * (t - y0) / (y1 - y0)

/-- The value at `(x, y)`: each row read at `x`, then a straight line between two rows.
Over `Rat`, the model's `interp` (`interpQ_eq`). -/
def interpQ : Rows → Rat → Rat → Rat
  | [], _, _ => 0
  | [p], x, _ => Table.interpQ p.2 x
  | p :: q :: rest, x, y =>
    if y ≤ q.1 then blendQ (Table.interpQ p.2 x) (Table.interpQ q.2 x) p.1 q.1 y
    else interpQ (q :: rest) x y

/-- A lowest value on `[xa, xb] × [a, b]`: between two rows, the line between their lowest values,
read at `a` and at `b`. Over `Rat`, the model's `rangeLo` (`rangeLoQ_eq`). -/
def rangeLoQ : Rows → Rat → Rat → Rat → Rat → Rat
  | [], _, _, _, _ => 0
  | [p], xa, xb, _, _ => Table.rangeLoQ p.2 xa xb
  | p :: q :: rest, xa, xb, a, b =>
    let lp := Table.rangeLoQ p.2 xa xb
    let lq := Table.rangeLoQ q.2 xa xb
    if b ≤ q.1 then min (blendQ lp lq p.1 q.1 a) (blendQ lp lq p.1 q.1 b)
    else if q.1 ≤ a then rangeLoQ (q :: rest) xa xb a b
    else min (min (blendQ lp lq p.1 q.1 a) lq) (rangeLoQ (q :: rest) xa xb q.1 b)

/-- A highest value on `[xa, xb] × [a, b]`: between two rows, the line between their highest
values, read at `a` and at `b`. Over `Rat`, the model's `rangeHi` (`rangeHiQ_eq`). -/
def rangeHiQ : Rows → Rat → Rat → Rat → Rat → Rat
  | [], _, _, _, _ => 0
  | [p], xa, xb, _, _ => Table.rangeHiQ p.2 xa xb
  | p :: q :: rest, xa, xb, a, b =>
    let hp := Table.rangeHiQ p.2 xa xb
    let hq := Table.rangeHiQ q.2 xa xb
    if b ≤ q.1 then max (blendQ hp hq p.1 q.1 a) (blendQ hp hq p.1 q.1 b)
    else if q.1 ≤ a then rangeHiQ (q :: rest) xa xb a b
    else max (max (blendQ hp hq p.1 q.1 a) hq) (rangeHiQ (q :: rest) xa xb q.1 b)

/-- The value at `y` when row `r` gives the value `g r` (the rows joined by straight lines).
Over `Rat`, the model's `interpG` (`interpGQ_eq`). -/
def interpGQ (g : List (Rat × Rat) → Rat) : Rows → Rat → Rat
  | [], _ => 0
  | [p], _ => g p.2
  | p :: q :: rest, y =>
    if y ≤ q.1 then blendQ (g p.2) (g q.2) p.1 q.1 y else interpGQ g (q :: rest) y

end Table2

end Englib
