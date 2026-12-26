/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Graph.Defs

/-!
# Slopes of network graphs: definitions

The definitions of `Englib.Core.NeuralNet.Slope` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

/-- Slope bounds of a node: for each entry, a row of the least slopes with respect to each input,
and a row of the greatest. -/
abbrev Slopes := Array (Array Rat) × Array (Array Rat)

/-- Row `k` of a matrix, empty if there is none. -/
def rowOf (S : Array (Array Rat)) (k : Nat) : Array Rat := S.getD k #[]

/-- The slopes of node `i`, empty if there are none. -/
def nodeS (ss : Array Slopes) (i : Nat) : Slopes := ss.getD i (#[], #[])

/-- The least slope with respect to input `j` of a sparse row over a node of slopes `S`. -/
def colLo (row : Array (Nat × Rat)) (S : Slopes) (j : Nat) : Rat :=
  row.foldl (fun s p =>
    s + (if 0 ≤ p.2 then p.2 * at0 (rowOf S.1 p.1) j else p.2 * at0 (rowOf S.2 p.1) j)) 0

/-- The greatest slope with respect to input `j` of a sparse row over a node of slopes `S`. -/
def colHi (row : Array (Nat × Rat)) (S : Slopes) (j : Nat) : Rat :=
  row.foldl (fun s p =>
    s + (if 0 ≤ p.2 then p.2 * at0 (rowOf S.2 p.1) j else p.2 * at0 (rowOf S.1 p.1) j)) 0

/-- The slopes after a map entry by entry whose own slope at entry `k` lies in `T k`, for `m`
entries and `n` inputs. -/
def scaleS (n m : Nat) (T : Nat → Rat × Rat) (S : Slopes) : Slopes :=
  ((Array.range m).map fun k => (Array.range n).map fun j =>
      imulLo (T k).1 (T k).2 (at0 (rowOf S.1 k) j) (at0 (rowOf S.2 k) j),
    (Array.range m).map fun k => (Array.range n).map fun j =>
      imulHi (T k).1 (T k).2 (at0 (rowOf S.1 k) j) (at0 (rowOf S.2 k) j))

/-- The slopes of the ReLU over `[lo, hi]`: 1 if `lo ≥ 0`, 0 if `hi ≤ 0`, else between. -/
def reluT (lo hi : Rat) : Rat × Rat := if 0 ≤ lo then (1, 1) else if hi ≤ 0 then (0, 0) else (0, 1)

/-- The slopes of the leaky ReLU of slope `a` over `[lo, hi]`. -/
def leakyT (a lo hi : Rat) : Rat × Rat :=
  if 0 ≤ lo then (1, 1) else if hi ≤ 0 then (a, a) else (min a 1, max a 1)

/-- The greatest slope of the sigmoid: `1/4`, its derivative at 0. -/
def sigSlope : Rat := 1 / 4

/-- The least of column `j` over the rows of a group. -/
def gminCol (S : Array (Array Rat)) (g : Array Nat) (j : Nat) : Rat :=
  match g.toList with
  | [] => 0
  | i :: is => is.foldl (fun m k => min m (at0 (rowOf S k) j)) (at0 (rowOf S i) j)

/-- The greatest of column `j` over the rows of a group. -/
def gmaxCol (S : Array (Array Rat)) (g : Array Nat) (j : Nat) : Rat :=
  match g.toList with
  | [] => 0
  | i :: is => is.foldl (fun m k => max m (at0 (rowOf S k) j)) (at0 (rowOf S i) j)

/-- The slopes of the reciprocal over `[lo, hi]`, which leaves out 0: between `−1 / e²` at the end
`e` nearest to 0 and at the other. -/
def recipT (lo hi : Rat) : Rat × Rat :=
  if 0 < lo then (-1 / (lo * lo), -1 / (hi * hi)) else (-1 / (hi * hi), -1 / (lo * lo))

/-- The slopes of an operation's output with respect to the `n` inputs, from the boxes and slopes
of the nodes before it; `none` where they are not computed (softmax, or an affine map whose bias
has not one entry per row). -/
def GOp.slope (n : Nat) (bs : Array (Array Rat × Array Rat)) (ss : Array Slopes) :
    GOp → Option Slopes
  | .affine s rows b =>
    if rows.size = b.size then
      let S := nodeS ss s
      some (rows.map fun row => (Array.range n).map (colLo row S),
        rows.map fun row => (Array.range n).map (colHi row S))
    else none
  | .relu s =>
    let (l, u) := nodeB bs s
    some (scaleS n l.size (fun k => reluT (at0 l k) (at0 u k)) (nodeS ss s))
  | .leaky s a =>
    let (l, u) := nodeB bs s
    some (scaleS n l.size (fun k => leakyT a (at0 l k) (at0 u k)) (nodeS ss s))
  | .sigmoid s => some (scaleS n (nodeB bs s).1.size (fun _ => (0, sigSlope)) (nodeS ss s))
  | .tanh s => some (scaleS n (nodeB bs s).1.size (fun _ => (0, 1)) (nodeS ss s))
  | .add a b =>
    let A := nodeS ss a
    let B := nodeS ss b
    some ((Array.range (nodeB bs a).1.size).map fun k => (Array.range n).map fun j =>
        at0 (rowOf A.1 k) j + at0 (rowOf B.1 k) j,
      (Array.range (nodeB bs a).1.size).map fun k => (Array.range n).map fun j =>
        at0 (rowOf A.2 k) j + at0 (rowOf B.2 k) j)
  | .maxpool s groups =>
    let S := nodeS ss s
    some (groups.map fun g => (Array.range n).map (gminCol S.1 g),
      groups.map fun g => (Array.range n).map (gmaxCol S.2 g))
  | .mul a b =>
    let A := nodeS ss a
    let B := nodeS ss b
    let (la, ua) := nodeB bs a
    let (lb, ub) := nodeB bs b
    let m := min la.size lb.size
    let SA := scaleS n m (fun k => (at0 lb k, at0 ub k)) A
    let SB := scaleS n m (fun k => (at0 la k, at0 ua k)) B
    some ((Array.range m).map fun k => (Array.range n).map fun j =>
        at0 (rowOf SA.1 k) j + at0 (rowOf SB.1 k) j,
      (Array.range m).map fun k => (Array.range n).map fun j =>
        at0 (rowOf SA.2 k) j + at0 (rowOf SB.2 k) j)
  | .square s =>
    let (l, u) := nodeB bs s
    some (scaleS n l.size (fun k => (2 * at0 l k, 2 * at0 u k)) (nodeS ss s))
  | .exp s =>
    let (l, u) := nodeB bs s
    some (scaleS n l.size (fun k => (expDn (at0 l k), expUp (at0 u k))) (nodeS ss s))
  | .recip s =>
    let (l, u) := nodeB bs s
    some (scaleS n l.size (fun k => recipT (at0 l k) (at0 u k)) (nodeS ss s))
  | .sin s | .cos s => some (scaleS n (nodeB bs s).1.size (fun _ => (-1, 1)) (nodeS ss s))
  | .softmax _ | .softrows _ _ => none

/-- The slopes of the input with respect to itself: the identity. -/
def idSlopes (n : Nat) : Slopes :=
  let I := (Array.range n).map fun k => (Array.range n).map fun j => if j = k then (1 : Rat) else 0
  (I, I)

/-- One step of `gSlopes`. -/
def slopeStep (n : Nat) (r : Bool × Array (Array Rat × Array Rat) × Array Slopes) (op : GOp) :
    Bool × Array (Array Rat × Array Rat) × Array Slopes :=
  (r.1 && op.ok r.2.1 && (op.slope n r.2.1 r.2.2).isSome, r.2.1.push (op.box r.2.1),
    r.2.2.push ((op.slope n r.2.1 r.2.2).getD (#[], #[])))

/-- Boxes and slopes through the graph over the input box `[l, u]`: whether every operation met
its conditions and had its slopes computed, the boxes and the slopes of all the nodes. -/
def gSlopes (ops : List GOp) (l u : Array Rat) :
    Bool × Array (Array Rat × Array Rat) × Array Slopes :=
  ops.foldl (slopeStep l.size) (true, #[(l, u)], #[idSlopes l.size])

/-- The slopes of the output of a network graph over the input box `[l, u]`, and whether they
were computed. -/
def outSlopes (ops : List GOp) (l u : Array Rat) : Bool × Slopes :=
  let r := gSlopes ops l u
  (r.1, nodeS r.2.2 ops.length)

/-- The greatest absolute slope of output `k` with respect to input `j`: `max(−lo, hi)`, which
is `max(|lo|, |hi|)` when `lo ≤ hi`, and at least `|s|` for every `s ∈ [lo, hi]`. -/
def absSlope (S : Slopes) (k j : Nat) : Rat :=
  max (-at0 (rowOf S.1 k) j) (at0 (rowOf S.2 k) j)

end NeuralNet

end Englib
