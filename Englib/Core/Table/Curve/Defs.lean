/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.ListChain.Defs

/-!
# Tables read on smooth curves: definitions

The definitions of `Englib.Core.Table.Curve` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section
universe u

namespace Englib

namespace Curve

/-- A point of a curve table: position `x`, value `y`, slope `d`. -/
abbrev Pt := Rat × Rat × Rat

/-- The control values of the piece from `p` to `q`, as fractions. -/
def c0 (p : Pt) : Rat := p.2.1
/-- Second control value: the value at `p` moved along its slope by a third of the piece. -/
def c1 (p q : Pt) : Rat := p.2.1 + (q.1 - p.1) * p.2.2 / 3
/-- Third control value: the value at `q` moved back along its slope by a third of the piece. -/
def c2 (p q : Pt) : Rat := q.2.1 - (q.1 - p.1) * q.2.2 / 3
/-- Last control value: the value at `q`. -/
def c3 (q : Pt) : Rat := q.2.1

/-- The table covers `[a, b]`: its first `x` is at most `a`, its last `x` at least `b`. -/
def covers (pts : List Pt) (a b : Rat) : Bool :=
  match pts.head?, pts.getLast? with
  | some p, some q => decide (p.1 ≤ a ∧ b ≤ q.1)
  | _, _ => false

/-- The three slopes of the control polygon of the piece from `p` to `q`; the slope of the piece
is always an average of them. -/
def dj (p q : Pt) (j : Nat) : Rat :=
  match j with
  | 0 => 3 * (c1 p q - c0 p) / (q.1 - p.1)
  | 1 => 3 * (c2 p q - c1 p q) / (q.1 - p.1)
  | _ => 3 * (c3 q - c2 p q) / (q.1 - p.1)

/-- Lowest slope bound of the piece. -/
def dLo (p q : Pt) : Rat := min (dj p q 0) (min (dj p q 1) (dj p q 2))

/-- Highest slope bound of the piece. -/
def dHi (p q : Pt) : Rat := max (dj p q 0) (max (dj p q 1) (dj p q 2))

/-- Points sorted by strictly increasing `x`: `Curve.Sorted` as a test over `Rat`, without
Mathlib (`Curve.SortedQ_eq`). -/
def SortedQ (pts : List Pt) : Prop := isChainB (fun p q => decide (p.1 < q.1)) pts = true

instance (pts : List Pt) : Decidable (SortedQ pts) := by unfold SortedQ; infer_instance

end Curve

end Englib

namespace Englib

namespace Curve

/-- A cubic in Bernstein form with control values `c₀ … c₃`, at `s` (`s` from 0 to 1 runs
along the piece). Over `Rat`, the model's `bern` (`bernQ_eq`). -/
def bernQ (c0 c1 c2 c3 s : Rat) : Rat :=
  c0 * (1 - s) ^ 3 + 3 * c1 * s * (1 - s) ^ 2 + 3 * c2 * s ^ 2 * (1 - s) + c3 * s ^ 3

/-- The blossom of the cubic: `bern c s = blossom c s s s`, and the control values of the part of
the cubic between `s = a` and `s = b` are `blossom` at `(a, a, a)`, `(a, a, b)`, `(a, b, b)` and
`(b, b, b)`. Over `Rat`, the model's `blossom` (`blossomQ_eq`). -/
def blossomQ (c0 c1 c2 c3 a b c : Rat) : Rat :=
  c0 * (1 - a) * (1 - b) * (1 - c) +
    c1 * (a * (1 - b) * (1 - c) + (1 - a) * b * (1 - c) + (1 - a) * (1 - b) * c) +
    c2 * (a * b * (1 - c) + a * (1 - b) * c + (1 - a) * b * c) + c3 * a * b * c

/-- Where `t` is along the piece from `p` to `q` (0 at `p`, 1 at `q`).
Over `Rat`, the model's `frac` (`fracQ_eq`). -/
def fracQ (p q : Pt) (t : Rat) : Rat := (t - p.1) / (q.1 - p.1)

/-- The piece of curve from `p` to `q`, at `t`. Over `Rat`, the model's `seg` (`segQ_eq`). -/
def segQ (p q : Pt) (t : Rat) : Rat := bernQ (c0 p : Rat) (c1 p q) (c2 p q) (c3 q) (fracQ p q t)

/-- A control value of the part `[a, b]` of the piece, at the blossom arguments chosen by
`i` (0 to 3 copies of `b`). Over `Rat`, the model's `part` (`partQ_eq`). -/
def partQ (p q : Pt) (a b : Rat) (i : Nat) : Rat :=
  let sa := fracQ p q a
  let sb := fracQ p q b
  match i with
  | 0 => blossomQ (c0 p : Rat) (c1 p q) (c2 p q) (c3 q) sa sa sa
  | 1 => blossomQ (c0 p : Rat) (c1 p q) (c2 p q) (c3 q) sa sa sb
  | 2 => blossomQ (c0 p : Rat) (c1 p q) (c2 p q) (c3 q) sa sb sb
  | _ => blossomQ (c0 p : Rat) (c1 p q) (c2 p q) (c3 q) sb sb sb

/-- Lowest control value of the part `[a, b]` of the piece: the piece is never lower there.
Over `Rat`, the model's `segLo` (`segLoQ_eq`). -/
def segLoQ (p q : Pt) (a b : Rat) : Rat :=
  min (min (partQ p q a b 0) (partQ p q a b 1)) (min (partQ p q a b 2) (partQ p q a b 3))

/-- Highest control value of the part `[a, b]` of the piece: the piece is never higher there.
Over `Rat`, the model's `segHi` (`segHiQ_eq`). -/
def segHiQ (p q : Pt) (a b : Rat) : Rat :=
  max (max (partQ p q a b 0) (partQ p q a b 1)) (max (partQ p q a b 2) (partQ p q a b 3))

/-- The value of the curve table at `t`. Over `Rat`, the model's `interp` (`interpQ_eq`). -/
def interpQ : List Pt → Rat → Rat
  | [], _ => 0
  | [p], _ => p.2.1
  | p :: q :: rest, t => if t ≤ q.1 then segQ p q t else interpQ (q :: rest) t

/-- A lower bound of the value on `[a, b]`. Over `Rat`, the model's `rangeLo` (`rangeLoQ_eq`). -/
def rangeLoQ : List Pt → Rat → Rat → Rat
  | [], _, _ => 0
  | [p], _, _ => p.2.1
  | p :: q :: rest, a, b =>
    if b ≤ q.1 then segLoQ p q a b
    else if q.1 ≤ a then rangeLoQ (q :: rest) a b
    else min (segLoQ p q a q.1) (rangeLoQ (q :: rest) q.1 b)

/-- An upper bound of the value on `[a, b]`. Over `Rat`, the model's `rangeHi` (`rangeHiQ_eq`). -/
def rangeHiQ : List Pt → Rat → Rat → Rat
  | [], _, _ => 0
  | [p], _, _ => p.2.1
  | p :: q :: rest, a, b =>
    if b ≤ q.1 then segHiQ p q a b
    else if q.1 ≤ a then rangeHiQ (q :: rest) a b
    else max (segHiQ p q a q.1) (rangeHiQ (q :: rest) q.1 b)

/-- The quadratic blossom of the control-polygon slopes: an average of them when `a` and `b` are
between 0 and 1. Over `Rat`, the model's `qb` (`qbQ_eq`). -/
def qbQ (e0 e1 e2 a b : Rat) : Rat :=
  e0 * (1 - a) * (1 - b) + e1 * (a * (1 - b) + (1 - a) * b) + e2 * a * b

/-- The slope of the control values of the part `[a, b]` of a piece (`j` = 0, 1, 2), per unit
of `t`; 0 when `a = b`. Over `Rat`, the model's `pe` (`peQ_eq`). -/
def peQ (p q : Pt) (a b : Rat) (j : Nat) : Rat :=
  if a = b then 0 else 3 * (partQ p q a b (j + 1) - partQ p q a b j) / (b - a)

/-- Lowest control slope of the part `[a, b]` of a piece.
Over `Rat`, the model's `pLo` (`pLoQ_eq`). -/
def pLoQ (p q : Pt) (a b : Rat) : Rat := min (peQ p q a b 0) (min (peQ p q a b 1) (peQ p q a b 2))

/-- Highest control slope of the part `[a, b]` of a piece.
Over `Rat`, the model's `pHi` (`pHiQ_eq`). -/
def pHiQ (p q : Pt) (a b : Rat) : Rat := max (peQ p q a b 0) (max (peQ p q a b 1) (peQ p q a b 2))

/-- A lower bound of the slope of the table on `[a, b]`: the parts of the pieces that `[a, b]`
meets. Over `Rat`, the model's `sLo` (`sLoQ_eq`). -/
def sLoQ : List Pt → Rat → Rat → Rat
  | p :: q :: rest, a, b =>
    if b ≤ q.1 then pLoQ p q a b
    else if q.1 ≤ a then sLoQ (q :: rest) a b
    else min (pLoQ p q a q.1) (sLoQ (q :: rest) q.1 b)
  | _, _, _ => 0

/-- An upper bound of the slope of the table on `[a, b]`.
Over `Rat`, the model's `sHi` (`sHiQ_eq`). -/
def sHiQ : List Pt → Rat → Rat → Rat
  | p :: q :: rest, a, b =>
    if b ≤ q.1 then pHiQ p q a b
    else if q.1 ≤ a then sHiQ (q :: rest) a b
    else max (pHiQ p q a q.1) (sHiQ (q :: rest) q.1 b)
  | _, _, _ => 0

/-- `Curve.SlopesIn` as a test over `Rat`, without Mathlib (`Curve.SlopesInQ_eq`). -/
def SlopesInQ (m M : Rat) (pts : List Pt) : Prop :=
  isChainB (fun p q => decide (m ≤ dLo p q ∧ dHi p q ≤ M)) pts = true

instance (m M : Rat) (pts : List Pt) : Decidable (SlopesInQ m M pts) := by
  unfold SlopesInQ; infer_instance

end Curve

end Englib
