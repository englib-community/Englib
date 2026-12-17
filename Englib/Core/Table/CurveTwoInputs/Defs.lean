/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.ListChain.Defs
public import Englib.Core.Table.Curve.Defs

/-!
# Tables of two inputs read on smooth curves: definitions

The definitions of `Englib.Core.Table.CurveTwoInputs` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section
universe u

namespace Englib

namespace Curve2

/-- The lowest value of `c σ` for `σ` from `lo` to `hi`. -/
def tLo (c lo hi : Rat) : Rat := min (c * lo) (c * hi)

/-- The highest value of `c σ` for `σ` from `lo` to `hi`. -/
def tHi (c lo hi : Rat) : Rat := max (c * lo) (c * hi)

/-- The weight of control value `j` in the blossom at `(a, b, c)`. -/
def wt (a b c : Rat) (j : Nat) : Rat :=
  match j with
  | 0 => (1 - a) * (1 - b) * (1 - c)
  | 1 => a * (1 - b) * (1 - c) + (1 - a) * b * (1 - c) + (1 - a) * (1 - b) * c
  | 2 => a * b * (1 - c) + a * (1 - b) * c + (1 - a) * b * c
  | _ => a * b * c

/-- The weight of control value `j` in control value `i` of the part from `sa` to `sb`. -/
def pw (sa sb : Rat) (i j : Nat) : Rat :=
  match i with
  | 0 => wt sa sa sa j
  | 1 => wt sa sa sb j
  | 2 => wt sa sb sb j
  | _ => wt sb sb sb j

/-- First blossom argument of part control value `i` of the part from `sa` to `sb`: the
arguments are `(sa, sa, sa)`, `(sa, sa, sb)`, `(sa, sb, sb)` and `(sb, sb, sb)`. -/
def arg1 (sa sb : Rat) (i : Nat) : Rat := if i < 3 then sa else sb

/-- Second blossom argument of part control value `i`. -/
def arg2 (sa sb : Rat) (i : Nat) : Rat := if i < 2 then sa else sb

/-- Third blossom argument of part control value `i`. -/
def arg3 (sa sb : Rat) (i : Nat) : Rat := if i < 1 then sa else sb

/-- A lower bound of `∑ⱼ wⱼ cⱼ` when each `cⱼ` is between `L j` and `H j`. -/
def comboLo (w L H : Nat → Rat) : Rat :=
  tLo (w 0) (L 0) (H 0) + tLo (w 1) (L 1) (H 1) + tLo (w 2) (L 2) (H 2) + tLo (w 3) (L 3) (H 3)

/-- An upper bound of `∑ⱼ wⱼ cⱼ` when each `cⱼ` is between `L j` and `H j`. -/
def comboHi (w L H : Nat → Rat) : Rat :=
  tHi (w 0) (L 0) (H 0) + tHi (w 1) (L 1) (H 1) + tHi (w 2) (L 2) (H 2) + tHi (w 3) (L 3) (H 3)

/-- Lowest of the ranges of the four part control values. -/
def hullLo (L H : Nat → Rat) (sa sb : Rat) : Rat :=
  min (min (comboLo (pw sa sb 0) L H) (comboLo (pw sa sb 1) L H))
    (min (comboLo (pw sa sb 2) L H) (comboLo (pw sa sb 3) L H))

/-- Highest of the ranges of the four part control values. -/
def hullHi (L H : Nat → Rat) (sa sb : Rat) : Rat :=
  max (max (comboHi (pw sa sb 0) L H) (comboHi (pw sa sb 1) L H))
    (max (comboHi (pw sa sb 2) L H) (comboHi (pw sa sb 3) L H))

/-- A lower bound of the change between part control values `i` and `i + 1`. -/
def stepLo (L H : Nat → Rat) (sa sb : Rat) (i : Nat) : Rat :=
  comboLo (fun j => pw sa sb (i + 1) j - pw sa sb i j) L H

/-- An upper bound of the change between part control values `i` and `i + 1`. -/
def stepHi (L H : Nat → Rat) (sa sb : Rat) (i : Nat) : Rat :=
  comboHi (fun j => pw sa sb (i + 1) j - pw sa sb i j) L H

/-- **Along `y` on the part from `sa` to `sb` of a piece of height `h`**: the lowest slope per
unit of `y`, from the changes between part control values; `ya`, `yb` are the ends of the part
in `y` (0 when they are equal). -/
def pyLo (L H : Nat → Rat) (sa sb ya yb : Rat) : Rat :=
  if ya = yb then 0 else
    3 * min (stepLo L H sa sb 0) (min (stepLo L H sa sb 1) (stepLo L H sa sb 2)) / (yb - ya)

/-- The highest slope per unit of `y` on the part (see `pyLo`). -/
def pyHi (L H : Nat → Rat) (sa sb ya yb : Rat) : Rat :=
  if ya = yb then 0 else
    3 * max (stepHi L H sa sb 0) (max (stepHi L H sa sb 1) (stepHi L H sa sb 2)) / (yb - ya)

end Curve2

end Englib

namespace Englib

namespace Curve2

open Curve

/-- A row of a two-input curve table: the value `y` of the second input; the curve of values
along the first input `x` (points `(x, value, slope along x)`); and the curve of slopes along `y`
(points `(x, slope along y, its slope along x)`). -/
abbrev Row := Rat × List Pt × List Pt

/-- A two-input curve table: its rows. -/
abbrev Rows := List Row

/-- The value of row `r` at `x`. Over `Rat`, the model's `val` (`valQ_eq`). -/
def valQ (r : Row) (x : Rat) : Rat := Curve.interpQ r.2.1 x

/-- The slope along `y` of row `r` at `x`. Over `Rat`, the model's `dy` (`dyQ_eq`). -/
def dyQ (r : Row) (x : Rat) : Rat := Curve.interpQ r.2.2 x

/-- Control value `j` (0 to 3) along `y` of the piece between rows `r` and `q`, at `x`: the
value at `r`; the value at `r` moved along its `y`-slope by a third of the piece; the same from
`q`; the value at `q`. Over `Rat`, the model's `ctl` (`ctlQ_eq`). -/
def ctlQ (r q : Row) (x : Rat) (j : Nat) : Rat :=
  match j with
  | 0 => valQ r x
  | 1 => valQ r x + (q.1 - r.1) * dyQ r x / 3
  | 2 => valQ q x - (q.1 - r.1) * dyQ q x / 3
  | _ => valQ q x

/-- Where `y` is between the rows `r` (0) and `q` (1).
Over `Rat`, the model's `yfrac` (`yfracQ_eq`). -/
def yfracQ (r q : Row) (y : Rat) : Rat := (y - r.1) / (q.1 - r.1)

/-- The piece of the table between rows `r` and `q`, at `(x, y)`.
Over `Rat`, the model's `seg2` (`seg2Q_eq`). -/
def seg2Q (r q : Row) (x y : Rat) : Rat :=
  bernQ (ctlQ r q x 0) (ctlQ r q x 1) (ctlQ r q x 2) (ctlQ r q x 3) (yfracQ r q y)

/-- The value of the table at `(x, y)` (below the first row the first piece goes on, above the
last row the last row is kept). Over `Rat`, the model's `interp` (`interpQ_eq`). -/
def interpQ : Rows → Rat → Rat → Rat
  | [], _, _ => 0
  | [r], x, _ => valQ r x
  | r :: q :: rest, x, y => if y ≤ q.1 then seg2Q r q x y else interpQ (q :: rest) x y

/-- Where `y` is between the rows `r` (0) and `q` (1), as a fraction. -/
def yf (r q : Row) (y : Rat) : Rat := (y - r.1) / (q.1 - r.1)

/-- Lows of the four control values of the piece between rows `r` and `q`, for `x` from `xa` to
`xb`, from range functions `lo`, `hi` of curve tables (of values, or of slopes along `x`). -/
def kL (lo hi : List Pt → Rat → Rat → Rat) (r q : Row) (xa xb : Rat) (j : Nat) : Rat :=
  match j with
  | 0 => lo r.2.1 xa xb
  | 1 => lo r.2.1 xa xb + (q.1 - r.1) * lo r.2.2 xa xb / 3
  | 2 => lo q.2.1 xa xb - (q.1 - r.1) * hi q.2.2 xa xb / 3
  | _ => lo q.2.1 xa xb

/-- Highs of the four control values (see `kL`). -/
def kH (lo hi : List Pt → Rat → Rat → Rat) (r q : Row) (xa xb : Rat) (j : Nat) : Rat :=
  match j with
  | 0 => hi r.2.1 xa xb
  | 1 => hi r.2.1 xa xb + (q.1 - r.1) * hi r.2.2 xa xb / 3
  | 2 => hi q.2.1 xa xb - (q.1 - r.1) * lo q.2.2 xa xb / 3
  | _ => hi q.2.1 xa xb

/-- A lower bound of the value of `ev` for `y` from `a` to `b`, when the control values of each
piece lie in the ranges `L`, `H`. -/
def recLo (L H : Row → Row → Nat → Rat) : Rows → Rat → Rat → Rat
  | r :: q :: rest, a, b =>
    if b ≤ q.1 then hullLo (L r q) (H r q) (yf r q a) (yf r q b)
    else if q.1 < a then recLo L H (q :: rest) a b
    else min (hullLo (L r q) (H r q) (yf r q a) (yf r q q.1)) (recLo L H (q :: rest) q.1 b)
  | _, _, _ => 0

/-- An upper bound of the value of `ev` (see `recLo`). -/
def recHi (L H : Row → Row → Nat → Rat) : Rows → Rat → Rat → Rat
  | r :: q :: rest, a, b =>
    if b ≤ q.1 then hullHi (L r q) (H r q) (yf r q a) (yf r q b)
    else if q.1 < a then recHi L H (q :: rest) a b
    else max (hullHi (L r q) (H r q) (yf r q a) (yf r q q.1)) (recHi L H (q :: rest) q.1 b)
  | _, _, _ => 0

/-- A lower bound of the value on the box `[xa, xb] × [ya, yb]`.
Over `Rat`, the model's `vLo` (`vLoQ_eq`). -/
def vLoQ (rows : Rows) (xa xb ya yb : Rat) : Rat :=
  recLo (fun r q => kL Curve.rangeLoQ Curve.rangeHiQ r q xa xb)
    (fun r q => kH Curve.rangeLoQ Curve.rangeHiQ r q xa xb) rows ya yb

/-- An upper bound of the value on the box. Over `Rat`, the model's `vHi` (`vHiQ_eq`). -/
def vHiQ (rows : Rows) (xa xb ya yb : Rat) : Rat :=
  recHi (fun r q => kL Curve.rangeLoQ Curve.rangeHiQ r q xa xb)
    (fun r q => kH Curve.rangeLoQ Curve.rangeHiQ r q xa xb) rows ya yb

/-- The last row's `y` is at least `b`. -/
def UpTo (rows : Rows) (b : Rat) : Prop := ∀ s ∈ rows.getLast?, b ≤ s.1

/-- A lower bound of the slope along `x` on the box `[xa, xb] × [ya, yb]`.
Over `Rat`, the model's `xsLo` (`xsLoQ_eq`). -/
def xsLoQ (rows : Rows) (xa xb ya yb : Rat) : Rat :=
  recLo (fun r q => kL Curve.sLoQ Curve.sHiQ r q xa xb)
    (fun r q => kH Curve.sLoQ Curve.sHiQ r q xa xb) rows ya yb

/-- An upper bound of the slope along `x` on the box.
Over `Rat`, the model's `xsHi` (`xsHiQ_eq`). -/
def xsHiQ (rows : Rows) (xa xb ya yb : Rat) : Rat :=
  recHi (fun r q => kL Curve.sLoQ Curve.sHiQ r q xa xb)
    (fun r q => kH Curve.sLoQ Curve.sHiQ r q xa xb) rows ya yb

/-- A lower bound of the slope along `y` on the box `[xa, xb] × [a, b]`.
Over `Rat`, the model's `ysLo` (`ysLoQ_eq`). -/
def ysLoQ : Rows → Rat → Rat → Rat → Rat → Rat
  | r :: q :: rest, xa, xb, a, b =>
    if b ≤ q.1 then
      pyLo (kL Curve.rangeLoQ Curve.rangeHiQ r q xa xb) (kH Curve.rangeLoQ Curve.rangeHiQ r q xa xb)
        (yf r q a) (yf r q b) a b
    else if q.1 ≤ a then ysLoQ (q :: rest) xa xb a b
    else min (pyLo (kL Curve.rangeLoQ Curve.rangeHiQ r q xa xb)
        (kH Curve.rangeLoQ Curve.rangeHiQ r q xa xb) (yf r q a) (yf r q q.1) a q.1)
      (ysLoQ (q :: rest) xa xb q.1 b)
  | _, _, _, _, _ => 0

/-- An upper bound of the slope along `y` on the box.
Over `Rat`, the model's `ysHi` (`ysHiQ_eq`). -/
def ysHiQ : Rows → Rat → Rat → Rat → Rat → Rat
  | r :: q :: rest, xa, xb, a, b =>
    if b ≤ q.1 then
      pyHi (kL Curve.rangeLoQ Curve.rangeHiQ r q xa xb) (kH Curve.rangeLoQ Curve.rangeHiQ r q xa xb)
        (yf r q a) (yf r q b) a b
    else if q.1 ≤ a then ysHiQ (q :: rest) xa xb a b
    else max (pyHi (kL Curve.rangeLoQ Curve.rangeHiQ r q xa xb)
        (kH Curve.rangeLoQ Curve.rangeHiQ r q xa xb) (yf r q a) (yf r q q.1) a q.1)
      (ysHiQ (q :: rest) xa xb q.1 b)
  | _, _, _, _, _ => 0

/-- The table covers the box `[xa, xb] × [ya, yb]`: at least two rows, the rows span `[ya, yb]`,
and both curves of every row span `[xa, xb]` (so nothing is read outside the table). -/
def covers (rows : Rows) (xa xb ya yb : Rat) : Bool :=
  decide (2 ≤ rows.length) &&
    (match rows.head? with
      | some r => decide (r.1 ≤ ya)
      | none => false) &&
    (match rows.getLast? with
      | some r => decide (yb ≤ r.1)
      | none => false) &&
    rows.all fun r => Curve.covers r.2.1 xa xb && Curve.covers r.2.2 xa xb

/-- Rows sorted by strictly increasing `y`, each with sorted curves: `Curve2.Sorted` as a test
over `Rat`, without Mathlib (`Curve2.SortedQ_eq`). -/
def SortedQ (rows : Rows) : Prop :=
  isChainB (fun r q => decide (r.1 < q.1)) rows = true ∧
    ∀ r ∈ rows, Curve.SortedQ r.2.1 ∧ Curve.SortedQ r.2.2

instance (rows : Rows) : Decidable (SortedQ rows) := by unfold SortedQ; infer_instance

end Curve2

end Englib
