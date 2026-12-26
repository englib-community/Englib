/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.SmoothLine.Defs

/-!
# Planes below and above the entries of a softmax: definitions

The definitions of `Englib.Core.NeuralNet.SoftmaxLine` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace SoftmaxLine

open SmoothLine (floorL expAbove expBelow)

/-- An input `x` of a softmax in `[l, u]`, with bounds of the exponentials that the lines need. -/
structure Entry where
  /-- The lower end. -/
  l : Rat
  /-- The upper end. -/
  u : Rat
  /-- A point about the middle. -/
  m : Rat
  /-- Above `e^l`. -/
  el : Rat
  /-- Above `e^u`. -/
  eu : Rat
  /-- Above `e^(−l)`. -/
  nl : Rat
  /-- Above `e^(−u)`. -/
  nu : Rat
  /-- Below `e^m`. -/
  pm : Rat
  /-- Above `e^m`. -/
  qm : Rat
  /-- Below `e^(−m)`. -/
  pn : Rat
  /-- Above `e^(−m)`. -/
  qn : Rat
  deriving Inhabited

/-- The entry of an interval. -/
def entry (l u : Rat) : Entry :=
  let m := floorL ((l + u) / 2)
  ⟨l, u, m, expUp l, expUp u, expUp (-l), expUp (-u), expDn m, expUp m, expDn (-m), expUp (-m)⟩

/-- A line above `e^(x_j − x_i)` as a function of `x_j − x_i`: slope and value at 0. -/
def above (i j : Entry) : Rat × Rat :=
  expAbove (j.el * i.nu) (j.eu * i.nl) (j.l - i.u) (j.u - i.l)

/-- A line below `e^(x_j − x_i)` as a function of `x_j − x_i`: slope and value at 0. -/
def below (i j : Entry) : Rat × Rat :=
  expBelow (j.pm * i.pn) (j.qm * i.qn) (j.m - i.m) (j.l - i.u) (j.u - i.l)

/-- The lines of `e^(x_j − x_i)` for the entries `j` of a row (1 for `j = i`). -/
def rowLines (line : Entry → Entry → Rat × Rat) (row : Array Entry) (i : Nat) :
    List (Nat × Rat × Rat) :=
  let p := row.getD i default
  (List.range row.size).map fun j =>
    (j, if j = i then (0, 1) else line p (row.getD j default))

/-- What the lines of a row give at the middles: about `Σ_j e^(x_j − x_i)`. -/
def middleSum (row : Array Entry) (i : Nat) (ls : List (Nat × Rat × Rat)) : Rat :=
  let p := row.getD i default
  ls.foldl (fun s q => s + (q.2.1 * ((row.getD q.1 default).m - p.m) + q.2.2)) 0

/-- **A plane below `B` times entry `i` of the softmax** of a row, the entry being in `[L, H]`: the
constant, and coefficients of entries of the row, from entry `r` of the vector. With
`Z = Σ_j e^(x_j − x_i)`, the entry `1 / Z` is at least `2 t − t² Z` for any `t`, and at most
`L + H − L H Z`; then `Z` is replaced by lines. -/
def plane (row : Array Entry) (r i : Nat) (B L H : Rat) : Rat × List (Nat × Rat) :=
  let make (ls : List (Nat × Rat × Rat)) (c f : Rat) : Rat × List (Nat × Rat) :=
    (c - f * (ls.map fun q => q.2.2).sum,
      (r + i, f * (ls.map fun q => q.2.1).sum) :: ls.map fun q => (r + q.1, -(f * q.2.1)))
  if 0 ≤ B then
    let ls := rowLines above row i
    let t := floorL (1 / middleSum row i ls)
    make ls (2 * B * t) (B * (t * t))
  else
    let L := max 0 L
    make (rowLines below row i) (B * (L + H)) (B * (L * H))

end SoftmaxLine

end NeuralNet

end Englib
