/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.NeuralNet.GraphDeployed

/-!
# Tests: many backward bounds in one sweep

Packed integers against the plain ones; the quick ranges against the ones found one by one, for a
graph with every operation; the leaves of a tree together against the leaves one by one, with slopes
and cuts. Checked when `Tests` is built: `#guard` fails the build if its Boolean is `false`.
-/

open Englib NeuralNet NeuralNet.GraphProof

namespace Englib.Tests.NetGraphFast

/-! ### Lanes -/

/-- Some integers of any sign, below `2^b` in size. -/
def some_ (b n : Nat) : List Int :=
  (List.range n).map fun i => ((i * 7919 + 13) ^ 5 % 2 ^ (b + 1) : Nat) - (2 ^ b : Int)

#guard
  let l := some_ 60 40
  let m := Lanes.masks 64 20 [30, 41, 50] 40
  let r := Lanes.split m (Lanes.join 64 l)
  Lanes.lanes m 40 (Lanes.join 64 l) == l &&
    Lanes.lanesN 64 40 r.1 == l.map (fun a => (a / 2 ^ 20).toNat) &&
    Lanes.lanesN 64 40 r.2 == l.map (fun a => (-(a / 2 ^ 20)).toNat) &&
    Lanes.capOf (r.1 ||| r.2) (2 ^ 60) m.caps == 2 ^ 41

/- A sweep that would need larger lanes says so, and the wider ones take over. -/
def big (k : Nat) : Sweep.Step :=
  .cell { lo := #[(k - 1, 2 ^ 60)], same := true, c := 0, d := 0, e := 2 ^ 70, abs := 2 ^ 60 }
#guard (Sweep.runWith 128 (fun k => if k = 0 then .cell { c := 1, d := -1, e := 0 } else big k) 9
  [(#[(8, 2 ^ 88)], 0)]).isNone
#guard (Sweep.run (fun k => if k = 0 then .cell { c := 2 ^ 44, d := -2 ^ 44, e := 0 } else big k) 5
  [(#[(4, 2 ^ 88)], 0)]).isSome

/-! ### Ranges -/

/-- Weights of any sign, not all multiples of a power of 2. -/
def weights (m n seed : Nat) : Array (Array (Nat × Rat)) :=
  (Array.range m).map fun i => (Array.range n).map fun j =>
    (j, (((i * 31 + j * 17 + seed * 7) * 7919 % 41 : Nat) - 20 : Rat) / 30)

/-- An affine map of node `s`. -/
def dense (s m n seed : Nat) : GOp :=
  .affine s (weights m n seed) ((Array.range m).map fun i : Nat => ((i : Rat) - 1) / 7)

/-- A graph with every operation; the reciprocal reads a number above 1. -/
def every : Array GOp := #[dense 0 6 3 1, .relu 1, dense 2 6 6 2, .leaky 3 (1 / 10), .add 3 4,
  dense 5 4 6 3, .sigmoid 6, .tanh 6, .mul 7 8, .square 6, dense 9 4 4 4, .softmax 11,
  .softrows 11 2, .maxpool 10 #[#[0, 1], #[2, 3, 1]], .exp 11, .sin 15, .cos 6,
  .affine 10 #[#[(0, 1)], #[(3, 1 / 3)]] #[1, 2], .recip 18, dense 19 3 2 5, .leaky 20 2,
  .leaky 20 (-1), dense 16 3 4 6, .add 22 23, dense 24 3 3 7]

/-- The factors of the planes of the two softmaxes. -/
def planes : Array (List (Nat × Rat)) := (Array.replicate every.size []).setIfInBounds 11
  [(0, 1), (1, 1 / 2), (3, 1)] |>.setIfInBounds 12 [(0, 1), (2, 1)]

/-- The greatest distance between the boxes of the quick ranges and those found one by one. -/
def apart (ar : Arith) (ops : Array GOp) (sl : Array (List (Nat × Rat))) (l u : Array Rat) :
    Option Rat := do
  let st ← forward ar ops (tabOf ops) l u ops.size
  let a := (GraphFast.rangesFast ar ops (tabOf ops) (GraphFast.frowsOf ops) sl st).st.bs
  let b := (ranges ar ops (tabOf ops) sl st).bs
  let gap (x y : Array Rat) : Rat :=
    if x.size = y.size then (Array.zipWith (fun p q => |p - q|) x y).foldl max 0 else 1000
  return (Array.zipWith (fun p q => max (gap p.1 q.1) (gap p.2 q.2)) a b).foldl max 0

/-- A distance that no use notices. -/
def tiny : Rat := 1 / 10 ^ 7

#guard (apart exactA every #[] #[-1, 0, 1 / 3] #[1 / 2, 1, 2 / 3]).any (· ≤ tiny)
#guard (apart exactA every planes #[-1, 0, 1 / 3] #[1 / 2, 1, 2 / 3]).any (· ≤ tiny)
#guard (apart exactA every #[] #[-20, 0, -7] #[30, 40, 2]).any (· ≤ 1 / 10)

/- The sweep gives an answer there: the ranges do not come from the slow way. -/
#guard
  let st := (forward exactA every (tabOf every) #[-1, 0, 1 / 3] #[1 / 2, 1, 2 / 3] every.size)
  st.any fun st =>
    let k := GraphFast.knownOf every (GraphFast.frowsOf every) st
    (GraphFast.sweepRanges k.cells (k.off.getD every.size 0) [0, 1, 2]).isSome

/- As run in floating point: the errors of the operations are in the cells. -/
def b16 : Prec :=
  { prod := none, acc := ⟨1 / 2 ^ 11, 1 / 2 ^ 25, 65504⟩, out := none }
#guard
  let ops := every.extract 0 6
  (apart (arithF b16 {}) ops #[] #[-1, 0, 1 / 3] #[1 / 2, 1, 2 / 3]).any (· ≤ tiny)

/-! ### Leaves -/

/-- A claim on the first output of the first operations. -/
def claim (n : Nat) (d : Rat) : Query :=
  ⟨every.extract 0 n, #[-1, 0, 1 / 3], #[1 / 2, 1, 2 / 3], [([1], d), ([0, -1], d)], []⟩

/-- A tree with splits below its ranges, on neurons and on the input, and slopes at some leaves. -/
def tree : Tree :=
  let leaf (q : Rat) : Tree := .leaf [{ slopes := #[[], [(0, q), (2, q / 2)]] }, {}]
  .ranges (.split 1 1 0 (.split 3 2 0 (leaf 0) (leaf (1 / 3))) (.split 0 0 (1 / 8) (leaf 1)
    (.split 1 0 (1 / 5) (leaf (-1)) (.ranges (leaf (1 / 2))))))

/-- The least bound that a tree proves, to about 1 / 1000, by halving. -/
def least (check : Rat → Bool) : Rat :=
  ((List.range 20).foldl (fun (lh : Rat × Rat) _ =>
    let m := (lh.1 + lh.2) / 2
    if check m then (lh.1, m) else (m, lh.2)) (-100, 100)).2

#guard [6, 10, 14, 25].all fun n =>
  least (fun d => GraphFast.check (claim n d) tree) = least fun d => check (claim n d) tree

/-- Whether the claims of a tree are proved together, without the slow way: its leaves under the
first ranges. -/
def quick (Q : Query) (t : Tree) : Bool :=
  (forward exactA Q.ops (tabOf Q.ops) Q.lo Q.hi Q.ops.size).any fun st =>
    let k := GraphFast.rangesFast exactA Q.ops (tabOf Q.ops) (GraphFast.frowsOf Q.ops) #[] st
    let ts := GraphFast.todo exactA Q t k.st [] []
    let ls := ((ts.map (·.o)).map (GraphFast.laneOf Q.ops)).toArray
    match Sweep.run (GraphFast.stepAt Q.ops k ls (GraphFast.marks Q.ops k ts)) k.cells.size
      (ts.map fun t => GraphFast.intPlane GraphFast.formBits k (GraphFast.goalPlane Q t.o)) with
    | none => false
    | some vs => (ts.zip vs).all fun p => GraphFast.goalOk p.1.o p.2

/-- The tree under its first ranges, without the inner ones. -/
def flat : Tree := .split 1 1 0 (.split 3 2 0 (.leaf [{}, {}]) (.leaf [{}, {}]))
  (.split 0 0 (1 / 8) (.leaf [{ slopes := #[[], [(0, 1)]] }, {}]) (.leaf [{}, {}]))

#guard [6, 10, 14, 25].all fun n =>
  let d := least fun d => check (claim n d) (.ranges flat)
  quick (claim n (d + 1 / 100)) flat && !quick (claim n (d - 1 / 100)) flat

end Englib.Tests.NetGraphFast
