/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.ListChain.Defs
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

/-- Slope range of the smaller of two values with ranges `A` and `B` and slope ranges `Sa` and `Sb`:
that of the first when it is the smaller one on the whole box, that of the second when it is, and
otherwise the range that spans both (the slope between two points on different sides of the
corner is an average of the two). For the greater of two values, swap `Sa` and `Sb`. -/
def minSlope (A B Sa Sb : Interval Rat) : Interval Rat :=
  if A.hi ≤ B.lo then Sa else if B.hi ≤ A.lo then Sb
  else ⟨min Sa.lo Sb.lo, max Sa.hi Sb.hi⟩

/-- The range `S` is above 0 (`up`) or below 0 (not `up`). -/
def signOk (up : Bool) (S : Interval Rat) : Bool :=
  if up then decide (0 < S.lo) else decide (S.hi < 0)

end Formula

end Englib

namespace Englib

namespace Formula

/-- `YSlopesIn` as a test over `Rat`, without Mathlib (`YSlopesInQ_eq`). -/
def YSlopesInQ (m M : Rat) (A : Interval Rat) (rows : Table2.Rows) : Prop :=
  isChainB (fun p q => decide (m * (q.1 - p.1) ≤
      Table.rangeLoQ q.2 A.lo A.hi - Table.rangeHiQ p.2 A.lo A.hi ∧
      Table.rangeHiQ q.2 A.lo A.hi - Table.rangeLoQ p.2 A.lo A.hi ≤ M * (q.1 - p.1))) rows = true

end Formula

end Englib

namespace Englib

namespace Formula

/-- Range of `sin` on `A` (as for the formula `sin`).
Over `Rat`, the model's `sinRange` (`sinRangeQ_eq`). -/
def sinRangeQ (A : Interval Rat) : Interval Rat := sinIQ A

/-- Range of `cos` on `A` (as for the formula `cos`).
Over `Rat`, the model's `cosRange` (`cosRangeQ_eq`). -/
def cosRangeQ (A : Interval Rat) : Interval Rat := cosIQ A

/-- Slope range of a table on `A`: the smallest and largest segment slopes, when the table is
sorted and covers `A`. Over `Rat`, the model's `tableSlope` (`tableSlopeQ_eq`). -/
def tableSlopeQ (pts : List (Rat × Rat)) (A : Interval Rat) : Option (Interval Rat) :=
  if Table.SortedQ pts ∧ Table.covers pts A.lo A.hi = true ∧ slopeMin pts ≤ slopeMax pts ∧
      Table.SlopesInQ (slopeMin pts) (slopeMax pts) pts then
    some ⟨slopeMin pts, slopeMax pts⟩
  else none

/-- Slope range of a curve table on `A`: from the control values of the parts of its pieces
that `A` meets, so it gets tight when `A` is small. The table must cover `A`.
Over `Rat`, the model's `curveSlope` (`curveSlopeQ_eq`). -/
def curveSlopeQ (pts : List Curve.Pt) (A : Interval Rat) : Option (Interval Rat) :=
  if Curve.SortedQ pts ∧ Curve.covers pts A.lo A.hi = true ∧
      Curve.sLoQ pts A.lo A.hi ≤ Curve.sHiQ pts A.lo A.hi then
    some ⟨Curve.sLoQ pts A.lo A.hi, Curve.sHiQ pts A.lo A.hi⟩
  else none

/-- The range of slopes along `x` of every row of a two-input table on `A` (`none` if a row has
none). Over `Rat`, the model's `xSlopeOf` (`xSlopeOfQ_eq`). -/
def xSlopeOfQ : Table2.Rows → Interval Rat → Option (Interval Rat)
  | [], _ => none
  | [p], A => tableSlopeQ p.2 A
  | p :: q :: rest, A =>
    match tableSlopeQ p.2 A, xSlopeOfQ (q :: rest) A with
    | some D, some E => some ⟨min D.lo E.lo, max D.hi E.hi⟩
    | _, _ => none

/-- A guess for the lowest slope along `y` between two neighbouring rows, for `x` in `A`.
Over `Rat`, the model's `yGuessLo` (`yGuessLoQ_eq`). -/
def yGuessLoQ (A : Interval Rat) : Table2.Rows → Rat
  | [p, q] => (Table.rangeLoQ q.2 A.lo A.hi - Table.rangeHiQ p.2 A.lo A.hi) / (q.1 - p.1)
  | p :: q :: r :: rest =>
    min ((Table.rangeLoQ q.2 A.lo A.hi - Table.rangeHiQ p.2 A.lo A.hi) / (q.1 - p.1))
      (yGuessLoQ A (q :: r :: rest))
  | _ => 0

/-- A guess for the highest slope along `y` between two neighbouring rows, for `x` in `A`.
Over `Rat`, the model's `yGuessHi` (`yGuessHiQ_eq`). -/
def yGuessHiQ (A : Interval Rat) : Table2.Rows → Rat
  | [p, q] => (Table.rangeHiQ q.2 A.lo A.hi - Table.rangeLoQ p.2 A.lo A.hi) / (q.1 - p.1)
  | p :: q :: r :: rest =>
    max ((Table.rangeHiQ q.2 A.lo A.hi - Table.rangeLoQ p.2 A.lo A.hi) / (q.1 - p.1))
      (yGuessHiQ A (q :: r :: rest))
  | _ => 0

instance (m M : Rat) (A : Interval Rat) (rows : Table2.Rows) : Decidable
    (YSlopesInQ m M A rows) := by
  unfold YSlopesInQ; infer_instance

/-- Slope range of a two-input table read at `(a, b)`, with `a` in `A` (slope `Sa`) and `b` in
`B` (slope `Sb`): `Rx · Sa + Ry · Sb`, with `Rx` the slopes along `x` of the rows and `Ry` the
slopes along `y` between rows. Over `Rat`, the model's `table2Slope` (`table2SlopeQ_eq`). -/
def table2SlopeQ (rows : Table2.Rows) (A B Sa Sb : Interval Rat) : Option (Interval Rat) :=
  if Table2.SortedQ rows ∧ Table2.covers rows A.lo A.hi B.lo B.hi = true ∧
      yGuessLoQ A rows ≤ yGuessHiQ A rows ∧
        YSlopesInQ (yGuessLoQ A rows) (yGuessHiQ A rows) A rows then
    match xSlopeOfQ rows A with
    | some R => some (Interval.addQ (Interval.mulQ R Sa)
        (Interval.mulQ ⟨yGuessLoQ A rows, yGuessHiQ A rows⟩ Sb))
    | none => none
  else none

/-- Slope range of a two-input curve table read at `(a, b)`, with `a` in `A` (slope `Sa`) and
`b` in `B` (slope `Sb`): `Rx · Sa + Ry · Sb`, with `Rx` the slopes along `x` and `Ry` the slopes
along `y` of the table on the box `A × B`.
Over `Rat`, the model's `curve2Slope` (`curve2SlopeQ_eq`). -/
def curve2SlopeQ (rows : Curve2.Rows) (A B Sa Sb : Interval Rat) : Option (Interval Rat) :=
  if Curve2.SortedQ rows ∧ Curve2.covers rows A.lo A.hi B.lo B.hi = true ∧
      Curve2.xsLoQ rows A.lo A.hi B.lo B.hi ≤ Curve2.xsHiQ rows A.lo A.hi B.lo B.hi ∧
      Curve2.ysLoQ rows A.lo A.hi B.lo B.hi ≤ Curve2.ysHiQ rows A.lo A.hi B.lo B.hi then
    some (Interval.addQ
      (Interval.mulQ ⟨Curve2.xsLoQ rows A.lo A.hi B.lo B.hi, Curve2.xsHiQ rows A.lo A.hi B.lo B.hi⟩
        Sa)
      (Interval.mulQ ⟨Curve2.ysLoQ rows A.lo A.hi B.lo B.hi, Curve2.ysHiQ rows A.lo A.hi B.lo B.hi⟩
        Sb))
  else none

/-- A range of slopes of a formula in input `k` on the box.
Over `Rat`, the model's `slope` (`slopeQ_eq`). -/
def slopeQ (box : Array (Interval Rat)) (k : Nat) : Formula → Option (Interval Rat)
  | var i => some (Interval.constQ (if i = k then 1 else 0))
  | const _ => some (Interval.constQ 0)
  | pi => some (Interval.constQ 0)
  | add a b =>
    match slopeQ box k a, slopeQ box k b with
    | some S, some T => some (Interval.addQ S T)
    | _, _ => none
  | sub a b =>
    match slopeQ box k a, slopeQ box k b with
    | some S, some T => some (Interval.subQ S T)
    | _, _ => none
  | neg a =>
    match slopeQ box k a with
    | some S => some (Interval.negQ S)
    | none => none
  | mul a b =>
    match slopeQ box k a, slopeQ box k b, encloseQ box a, encloseQ box b with
    | some Sa, some Sb, some A, some B =>
      some (Interval.addQ (Interval.mulQ A Sb) (Interval.mulQ B Sa))
    | _, _, _, _ => none
  | div a b =>
    match slopeQ box k a, slopeQ box k b, encloseQ box a, encloseQ box b with
    | some Sa, some Sb, some A, some B =>
      divIQ (Interval.subQ (Interval.mulQ Sa B) (Interval.mulQ A Sb)) (Interval.mulQ B B)
    | _, _, _, _ => none
  | pow a n =>
    match slopeQ box k a, encloseQ box a with
    | some Sa, some A =>
      some (Interval.mulQ (Interval.mulQ (Interval.constQ n) (powIQ A (n - 1))) Sa)
    | _, _ => none
  | sqrt a =>
    match slopeQ box k a, encloseQ box a with
    | some Sa, some A =>
      match sqrtI A with
      | some Q =>
        match divIQ (Interval.constQ 1) (Interval.mulQ (Interval.constQ 2) Q) with
        | some D => some (Interval.mulQ D Sa)
        | none => none
      | none => none
    | _, _ => none
  | exp a =>
    match slopeQ box k a, encloseQ box a with
    | some Sa, some A => some (Interval.mulQ (expIQ A) Sa)
    | _, _ => none
  | log a =>
    match slopeQ box k a, encloseQ box a with
    | some Sa, some A =>
      match divIQ (Interval.constQ 1) A with
      | some D => some (Interval.mulQ D Sa)
      | none => none
    | _, _ => none
  | sin a =>
    match slopeQ box k a, encloseQ box a with
    | some Sa, some A => some (Interval.mulQ (cosRangeQ A) Sa)
    | _, _ => none
  | cos a =>
    match slopeQ box k a, encloseQ box a with
    | some Sa, some A => some (Interval.mulQ (Interval.negQ (sinRangeQ A)) Sa)
    | _, _ => none
  | table a pts =>
    match slopeQ box k a, encloseQ box a with
    | some Sa, some A =>
      match tableSlopeQ pts A with
      | some D => some (Interval.mulQ D Sa)
      | none => none
    | _, _ => none
  | table2 a b rows =>
    match slopeQ box k a, encloseQ box a, slopeQ box k b, encloseQ box b with
    | some Sa, some A, some Sb, some B => table2SlopeQ rows A B Sa Sb
    | _, _, _, _ => none
  | curve a pts =>
    match slopeQ box k a, encloseQ box a with
    | some Sa, some A =>
      match curveSlopeQ pts A with
      | some D => some (Interval.mulQ D Sa)
      | none => none
    | _, _ => none
  | curve2 a b rows =>
    match slopeQ box k a, encloseQ box a, slopeQ box k b, encloseQ box b with
    | some Sa, some A, some Sb, some B => curve2SlopeQ rows A B Sa Sb
    | _, _, _, _ => none
  | atan a =>
    match slopeQ box k a, encloseQ box a with
    | some Sa, some A =>
      match divIQ (Interval.constQ 1) (Interval.addQ (Interval.constQ 1) (powIQ A 2)) with
      | some D => some (Interval.mulQ D Sa)
      | none => none
    | _, _ => none
  | asin a =>
    match slopeQ box k a, encloseQ box a with
    | some Sa, some A =>
      match sqrtI (Interval.subQ (Interval.constQ 1) (powIQ A 2)) with
      | some Q =>
        match divIQ (Interval.constQ 1) Q with
        | some D => some (Interval.mulQ D Sa)
        | none => none
      | none => none
    | _, _ => none
  | minOf a b =>
    match slopeQ box k a, slopeQ box k b, encloseQ box a, encloseQ box b with
    | some Sa, some Sb, some A, some B => some (minSlope A B Sa Sb)
    | _, _, _, _ => none
  | maxOf a b =>
    match slopeQ box k a, slopeQ box k b, encloseQ box a, encloseQ box b with
    | some Sa, some Sb, some A, some B => some (minSlope A B Sb Sa)
    | _, _, _, _ => none
  | absOf a =>
    match slopeQ box k a, encloseQ box a with
    | some Sa, some A => some (minSlope A (Interval.negQ A) (Interval.negQ Sa) Sa)
    | _, _ => none

/-- On the box, the slope range or the derivative range keeps one sign: above 0 (`up`) or below 0
(not `up`). Over `Rat`, the model's `slopeSignOk` (`slopeSignOkQ_eq`). -/
def slopeSignOkQ (f : Formula) (k : Nat) (up : Bool) (box : Array (Interval Rat)) : Bool :=
  (match slopeQ box k f with
    | some S => signOk up S
    | none => false) ||
  (match encloseQ box f, encloseQ box (diff k f) with
    | some _, some J => signOk up J
    | _, _ => false)

/-- Width of the slope range of `f` in input `k` on a box (`none` when there is none).
Over `Rat`, the model's `slopeWidth` (`slopeWidthQ_eq`). -/
def slopeWidthQ (f : Formula) (k : Nat) (box : Array (Interval Rat)) : Option Rat :=
  (slopeQ box k f).map fun S => S.hi - S.lo

/-- Score of cutting input `i` in two: the larger width of the slope range on the two halves.
Over `Rat`, the model's `cutScore` (`cutScoreQ_eq`). -/
def cutScoreQ (f : Formula) (k : Nat) (box : Array (Interval Rat)) (i : Nat) : Option Rat :=
  match box[i]? with
  | some I =>
    if I.lo < I.hi then
      match slopeWidthQ f k (box.set! i (halves I).1), slopeWidthQ f k (box.set! i
          (halves I).2) with
      | some a, some b => some (max a b)
      | _, _ => none
    else none
  | none => none

/-- The input to cut: the one whose cut narrows the slope range most (the widest range when no
cut gives a range). Any choice is sound. Over `Rat`, the model's `cutIndex` (`cutIndexQ_eq`). -/
def cutIndexQ (f : Formula) (k : Nat) (box : Array (Interval Rat)) : Nat :=
  let best := (List.range box.size).foldl (fun (best : Option (Nat × Rat)) i =>
    match cutScoreQ f k box i, best with
    | some s, some (_, b) => if s < b then some (i, s) else best
    | some s, none => some (i, s)
    | none, _ => best) none
  match best with
  | some (i, _) => i
  | none => widest box

/-- Check the sign of the slope on the box; if that fails, cut the widest range in two and check
both halves, up to `d` levels deep (at most `2ᵈ` pieces).
Over `Rat`, the model's `monoSplit` (`monoSplitQ_eq`). -/
def monoSplitQ (f : Formula) (k : Nat) (up : Bool) : Nat → Array (Interval Rat) → Bool
  | 0, box => slopeSignOkQ f k up box
  | d + 1, box =>
    slopeSignOkQ f k up box ||
      (if h : cutIndexQ f k box < box.size then
        monoSplitQ f k up d (box.set (cutIndexQ f k box) (halves box[cutIndexQ f k box]).1 h) &&
          monoSplitQ f k up d (box.set (cutIndexQ f k box) (halves box[cutIndexQ f k box]).2 h)
      else false)

end Formula

end Englib
