/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Optimization.LinearRange.Defs

@[expose] public section

/-!
# Networks of measured distances: definitions

The definitions of `Englib.Geomatic.DistanceNetwork` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

The unknowns are the displacements of the points from the positions of the drawing: coordinate
`c` of point `p` is unknown `p · dim + c`.

## Field

ANZSRC 2020 `401306`
-/

namespace Englib.DistanceNetwork

open Englib.LinearRange

/-- The range of each unknown, as `(least, greatest)`. -/
abbrev Box := Array (Rat × Rat)

/-- The range of unknown `k`; `(0, 0)` beyond the box. -/
def side (box : Box) (k : Nat) : Rat × Rat := box.getD k (0, 0)

/-- Sum of `f` over the coordinates. -/
def sumTo (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | c + 1 => sumTo f c + f c

/-- The difference of the drawing positions of the points `i` and `j` in coordinate `c`. -/
def leg (at0 : Array Rat) (dim i j c : Nat) : Rat :=
  at0.getD (j * dim + c) 0 - at0.getD (i * dim + c) 0

/-- The square of the distance of the drawing. -/
def drawn (at0 : Array Rat) (dim i j : Nat) : Rat :=
  sumTo (fun c => leg at0 dim i j c * leg at0 dim i j c) dim

/-- The largest size of the difference of two displacements in coordinate `c`, over the box. -/
def reach (box : Box) (dim i j c : Nat) : Rat :=
  let a := (side box (j * dim + c)).1 - (side box (i * dim + c)).2
  let b := (side box (j * dim + c)).2 - (side box (i * dim + c)).1
  max (-a) b

/-- A bound on the square of the difference of the displacements of two points. -/
def slack (box : Box) (dim i j : Nat) : Rat :=
  sumTo (fun c => reach box dim i j c * reach box dim i j c) dim

/-- The part of the squared distance that is linear in the displacements, halved: `u₀ · w`. -/
def along (at0 : Array Rat) (dim i j : Nat) : Terms :=
  (List.range dim).flatMap fun c =>
    [(j * dim + c, leg at0 dim i j c), (i * dim + c, -leg at0 dim i j c)]

/-- A measured distance between two points: the limits within which it lies. -/
structure Dist where
  /-- The first point. -/
  i : Nat
  /-- The second point. -/
  j : Nat
  /-- The least distance. -/
  low : Rat
  /-- The greatest distance. -/
  high : Rat

/-- The linear limit that a distance puts on the displacements, given the box. -/
def row (at0 : Array Rat) (dim : Nat) (box : Box) (d : Dist) : Row :=
  { terms := along at0 dim d.i d.j
    low := some ((d.low * d.low - drawn at0 dim d.i d.j - slack box dim d.i d.j) / 2)
    high := some ((d.high * d.high - drawn at0 dim d.i d.j) / 2) }

/-- The rows of all the distances. -/
def rows (at0 : Array Rat) (dim : Nat) (box : Box) (ds : Array Dist) : Array Row :=
  ds.map (row at0 dim box)

/-- The run of the unknown `j`, whose sum so far is `s`, and what follows, with one term for each
unknown: for terms sorted by unknown. -/
def mergeRuns (j : Nat) (s : Rat) : Terms → Terms
  | [] => [(j, s)]
  | t :: ts => if t.1 = j then mergeRuns j (s + t.2) ts else (j, s) :: mergeRuns t.1 t.2 ts

/-- One term for each unknown, with the same value. -/
def merged (ts : Terms) : Terms :=
  match ts.mergeSort (fun a b => a.1 ≤ b.1) with
  | [] => []
  | t :: rest => mergeRuns t.1 t.2 rest

/-- The least value that the expression takes over the box. -/
def boxMin (box : Box) : Terms → Rat
  | [] => 0
  | t :: ts => t.2 * (if 0 ≤ t.2 then (side box t.1).1 else (side box t.1).2) + boxMin box ts

/-- A lower bound on `c`: the rows that the multipliers use, and what is left over the box.
`none` if a row does not exist. Every choice of multipliers gives a true bound. -/
def lower (rs : Array Row) (box : Box) (c : Terms) (y : List (Nat × Rat)) : Option Rat :=
  match combine rs y with
  | some (ts, s) => some (s + boxMin box (merged (c ++ negate ts)))
  | none => none

/-- A tightening of the range of one unknown. -/
structure Tighten where
  /-- The unknown. -/
  k : Nat
  /-- Multipliers for a lower bound. -/
  low : Option (List (Nat × Rat))
  /-- Multipliers for an upper bound. -/
  high : Option (List (Nat × Rat))

/-- The range of one unknown, narrowed by what the multipliers show. -/
def tighten (rs : Array Row) (box next : Box) (t : Tighten) : Box :=
  let old := side next t.k
  let lo := match t.low.bind (lower rs box [(t.k, 1)]) with
    | some b => max old.1 b
    | none => old.1
  let hi := match t.high.bind (lower rs box [(t.k, -1)]) with
    | some b => min old.2 (-b)
    | none => old.2
  next.setIfInBounds t.k (lo, hi)

/-- One round: every tightening uses the box of the start of the round. -/
def round (at0 : Array Rat) (dim : Nat) (ds : Array Dist) (box : Box) (ts : List Tighten) : Box :=
  let rs := rows at0 dim box ds
  ts.foldl (tighten rs box) box

/-- The box after all the rounds. -/
def narrowed (at0 : Array Rat) (dim : Nat) (ds : Array Dist) (box : Box)
    (rounds : List (List Tighten)) : Box :=
  rounds.foldl (round at0 dim ds) box

end Englib.DistanceNetwork
