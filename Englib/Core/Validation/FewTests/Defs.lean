/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# A bound over a whole domain from a few tests: definitions

The definitions of `Englib.Core.Validation.FewTests` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace FewTests

/-- The slopes allowed along one input: from `lo` to `hi`, `none` for no limit on that side. A
rising trend is `⟨some 0, none⟩`, a slope of at most `L` either way `⟨some (-L), some L⟩`. -/
structure Slope where
  /-- The least slope (`none`: no limit). -/
  lo : Option Rat
  /-- The greatest slope (`none`: no limit). -/
  hi : Option Rat
  deriving Repr, Inhabited, DecidableEq

/-- Some slope is allowed: the least is at most the greatest. -/
def Slope.ok (s : Slope) : Bool :=
  match s.lo, s.hi with
  | some a, some b => decide (a ≤ b)
  | _, _ => true

/-- The slopes of `-f` when `s` holds those of `f`. -/
def Slope.neg (s : Slope) : Slope := ⟨s.hi.map (- ·), s.lo.map (- ·)⟩

/-- The most the quantity can rise when the input moves by `h`: the greatest `m * h` over the
allowed slopes `m`; `none` if there is no limit. -/
def Slope.rise (s : Slope) (h : Rat) : Option Rat :=
  if 0 < h then s.hi.map (· * h) else if h < 0 then s.lo.map (· * h) else some 0

/-- The most the quantity can rise when the input moves by any amount from `p` to `q`: it is
reached at one of the two ends. -/
def Slope.riseIn (s : Slope) (p q : Rat) : Option Rat :=
  match s.rise p, s.rise q with
  | some a, some b => some (max a b)
  | _, _ => none

/-- The sum of `f 0, …, f (n - 1)`; `none` (no limit) if one of them is. -/
def total (f : Nat → Option Rat) : Nat → Option Rat
  | 0 => some 0
  | n + 1 =>
    match f n with
    | none => none
    | some b =>
      match total f n with
      | none => none
      | some a => some (a + b)

/-- A box: the two ends of each input. -/
abbrev Box := Array (Rat × Rat)

/-- The most the quantity can rise from the point `x` to the point `y`. -/
def cost (s : Array Slope) (x y : Array Rat) (n : Nat) : Option Rat :=
  total (fun j => (s.getD j default).rise (y.getD j 0 - x.getD j 0)) n

/-- The most the quantity can rise from any point of the box `T` to any point of the box `C`. -/
def costIn (s : Array Slope) (T C : Box) (n : Nat) : Option Rat :=
  total (fun j =>
    let t := T.getD j (0, 0)
    let c := C.getD j (0, 0)
    (s.getD j default).riseIn (c.1 - t.2) (c.2 - t.1)) n

/-- A test: where it was made and what it says. -/
structure Test where
  /-- The inputs as set. Used only to show that the tests agree with the assumption. -/
  at_ : Array Rat
  /-- The box that holds the true inputs of the test. The bounds use this box. -/
  range : Box
  /-- The quantity was at least this. -/
  lo : Rat
  /-- The quantity was at most this. -/
  hi : Rat
  deriving Repr, Inhabited

/-- The same test seen for `-f`. -/
def Test.neg (t : Test) : Test := ⟨t.at_, t.range, -t.hi, -t.lo⟩

/-- The evidence for one side of the claim: the domain cut into cells, each with the number of the
test that proves the bound there. -/
inductive Cover where
  /-- This test proves the bound in the whole cell. -/
  | test (i : Nat)
  /-- The cell is cut where input `j` is `v`: first the part below, then the part above. -/
  | cut (j : Nat) (v : Rat) (below above : Cover)
  deriving Repr, Inhabited

/-- One test proves `f ≤ H` in the cell `C`. -/
def leafOk (s : Array Slope) (n : Nat) (t : Test) (C : Box) (H : Rat) : Bool :=
  match costIn s t.range C n with
  | some c => decide (t.hi + c ≤ H)
  | none => false

/-- **The check of one side**: in every cell, its test proves `f ≤ H`. -/
def Cover.check (s : Array Slope) (n : Nat) (ts : Array Test) (H : Rat) : Cover → Box → Bool
  | .test i, C =>
    match ts[i]? with
    | some t => leafOk s n t C H
    | none => false
  | .cut j v p q, C =>
    match C[j]? with
    | some (a, b) => p.check s n ts H (C.set! j (a, v)) && q.check s n ts H (C.set! j (v, b))
    | none => false

/-- A claim, with its tests, its assumption and its evidence. -/
structure Problem where
  /-- The number of inputs. -/
  n : Nat
  /-- **The assumption**: the slopes allowed along each input. -/
  slopes : Array Slope
  /-- The domain of use. -/
  dom : Box
  /-- The box where the assumption is made: it holds the domain and the tests. -/
  region : Box
  /-- The tests. -/
  tests : Array Test
  /-- The claim `low ≤ f`, and its evidence. -/
  low : Option (Rat × Cover)
  /-- The claim `f ≤ high`, and its evidence. -/
  high : Option (Rat × Cover)

/-- Two tests can both be true of one quantity with the allowed slopes: from the first to the
second it does not have to rise more than it can. -/
def pairOk (s : Array Slope) (n : Nat) (t u : Test) : Bool :=
  match cost s t.at_ u.at_ n with
  | some c => decide (u.lo ≤ t.hi + c)
  | none => true

/-- Every interval of the box `B` lies in that of the box `A`. -/
def within (n : Nat) (A B : Box) : Bool :=
  (List.range n).all fun j =>
    let a := A.getD j (0, 0)
    let b := B.getD j (0, 0)
    decide (a.1 ≤ b.1) && decide (b.2 ≤ a.2)

/-- The inputs as set lie in the box of the test. -/
def Test.inside (n : Nat) (t : Test) : Bool :=
  (List.range n).all fun j =>
    let r := t.range.getD j (0, 0)
    let x := t.at_.getD j 0
    decide (r.1 ≤ x) && decide (x ≤ r.2)

/-- The assumption can be met: some slope is allowed along each input. -/
def Problem.slopesOk (P : Problem) : Bool :=
  (List.range P.n).all fun j => (P.slopes.getD j default).ok

/-- The region holds the domain and the tests, and the inputs of each test lie in its box. -/
def Problem.placesOk (P : Problem) : Bool :=
  within P.n P.region P.dom &&
    P.tests.all fun t => within P.n P.region t.range && t.inside P.n

/-- The tests do not contradict the assumption: checked for each pair, so the work grows with the
square of the number of tests. -/
def Problem.agree (P : Problem) : Bool :=
  P.tests.all fun t => P.tests.all fun u => pairOk P.slopes P.n t u

/-- The evidence of `f ≤ high`. -/
def Problem.highOk (P : Problem) : Bool :=
  match P.high with
  | some (H, p) => p.check P.slopes P.n P.tests H P.dom
  | none => true

/-- The evidence of `low ≤ f`: that of `-f ≤ -low`. -/
def Problem.lowOk (P : Problem) : Bool :=
  match P.low with
  | some (L, p) => p.check (P.slopes.map Slope.neg) P.n (P.tests.map Test.neg) (-L) P.dom
  | none => true

/-- **The check of a certificate.** -/
def Problem.check (P : Problem) : Bool :=
  P.slopesOk && P.placesOk && P.agree && P.lowOk && P.highOk

end FewTests

end Englib
