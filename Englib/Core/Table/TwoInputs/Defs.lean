/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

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

/-- The straight line from `u` at `y0` to `v` at `y1`, at `t`.
Over `Rat`, the model's `blend` (`blendQ_eq`). -/
def blendQ (u v : Rat) (y0 y1 : Rat) (t : Rat) : Rat := u + (v - u) * (t - y0) / (y1 - y0)

/-- The table covers `[xa, xb] × [a, b]`: the rows cover `[a, b]` and every row covers
`[xa, xb]`. -/
def covers (rows : Rows) (xa xb a b : Rat) : Bool :=
  Table.covers (rows.map fun r => (r.1, 0)) a b && rows.all fun r => Table.covers r.2 xa xb

/-- The value at `y` when row `r` gives the value `g r` (the rows joined by straight lines).
Over `Rat`, the model's `interpG` (`interpGQ_eq`). -/
def interpGQ (g : List (Rat × Rat) → Rat) : Rows → Rat → Rat
  | [], _ => 0
  | [p], _ => g p.2
  | p :: q :: rest, y =>
    if y ≤ q.1 then blendQ (g p.2) (g q.2) p.1 q.1 y else interpGQ g (q :: rest) y

end Table2

end Englib
