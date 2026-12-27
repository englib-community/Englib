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
  .cell { lo := .of #[(k - 1, 2 ^ 60)], same := true, c := 0, d := 0, e := 2 ^ 70, abs := 2 ^ 60 }
#guard (Sweep.runWith 128 (fun k => if k = 0 then .cell { c := 1, d := -1, e := 0 } else big k) 9
  [(#[(8, 2 ^ 88)], 0)]).isNone
#guard (Sweep.run (fun k => if k = 0 then .cell { c := 2 ^ 44, d := -2 ^ 44, e := 0 } else big k) 5
  [(#[(4, 2 ^ 88)], 0)]).isSome

/-! ### Rows -/

-- A row of terms, added in every lane, as terms one by one.
#guard
  let ts : Array (Nat × Int) := #[(0, 5), (2, -(2 ^ 70)), (2, 3), (1, 0), (3, -1)]
  let T : Array Int := #[1, -2, 3, 2 ^ 90]
  (Sweep.Row.of ts).terms == ts && [7, 0, -(2 ^ 65) - 1].all fun A =>
    Sweep.addRow 0 (.of ts) A T == Sweep.addTerms 0 ts A T

/-- The rows of a convolution of 2 channels on 3 entries, with a kernel of 2 weights. -/
def conv : Array (Array (Nat × Rat)) :=
  (Array.range 4).map fun i => #[(i % 2, 1 / 3 + i / 2), (i % 2 + 1, -5 / 4), (i % 2 + 3, 2)]

-- Rows that share their parts are the rows, and entries are grouped by the place that they see.
#guard GraphFast.frowsAt conv |>.zip conv |>.all fun p =>
  p.1.row.terms == p.2.map (fun t =>
    let q := t.2 * 2 ^ Sweep.fracBits
    (t.1, q.num.tdiv q.den)) &&
    p.1.weights.dev == (p.2.filter fun t => !GraphFast.exactQ Sweep.fracBits t.2).size
#guard [(3 / 2 : Rat), -3 / 2, 1 / 3, -1 / 3, 0, 1 / 2 ^ 50, -1 / 2 ^ 50].map
  (GraphFast.roundOf 1) == [(6, 0), (7, 0), (0, 1), (0, 1), (0, 0), (0, 1), (0, 1)]
#guard GraphFast.grouped #[.affine 0 conv #[0, 0, 0, 0], .add 1 1] 2 [0, 1, 2, 3] == [0, 2, 1, 3]
#guard (intRows (.affine 0 conv #[])).den == 12 &&
  (intRows (.affine 0 conv #[])).row 2 == #[(0, 16), (1, -15), (3, 24)]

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
  let a := (GraphFast.rangesFast ar ops (tabOf ops) (GraphFast.frowsOf ops) {} sl st).st.bs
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
    let k := GraphFast.knownOf {} every (GraphFast.frowsOf every) st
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
    let k := GraphFast.rangesFast exactA Q.ops (tabOf Q.ops) (GraphFast.frowsOf Q.ops) {} #[] st
    let ts := GraphFast.todo exactA Q t k.st [] []
    let ls := ((ts.map (·.o)).map (GraphFast.laneOf Q.ops)).toArray
    match Sweep.run (GraphFast.stepAt Q.ops k ls (GraphFast.marks {} Q.ops k ts)) k.cells.size
      (ts.map fun t => GraphFast.intPlane GraphFast.formBits k.at k.lo
        (GraphFast.goalPlane Q t.o)) with
    | none => false
    | some vs => (ts.zip vs).all fun p => GraphFast.goalOk p.1.o p.2

/-- The tree under its first ranges, without the inner ones. -/
def flat : Tree := .split 1 1 0 (.split 3 2 0 (.leaf [{}, {}]) (.leaf [{}, {}]))
  (.split 0 0 (1 / 8) (.leaf [{ slopes := #[[], [(0, 1)]] }, {}]) (.leaf [{}, {}]))

#guard [6, 10, 14, 25].all fun n =>
  let d := least fun d => check (claim n d) (.ranges flat)
  quick (claim n (d + 1 / 100)) flat && !quick (claim n (d - 1 / 100)) flat

/-! ### Twins -/

/-- `weights` with each entry changed by at most `d`. -/
def changed (m n seed : Nat) (d : Rat) : Array (Array (Nat × Rat)) :=
  (weights m n seed).mapIdx fun i r => r.map fun p =>
    (p.1, p.2 + if (i + p.1) % 2 = 0 then d else -d)

/-- A network with a residual connection (nodes 1 to 5), its copy with weights changed by at most
`d` (6 to 10), and the difference of the outputs (12). -/
def pair (d : Rat) : Array GOp :=
  let net (o : Nat) (d : Rat) : Array GOp := #[.affine 0 (changed 4 2 1 d) #[0, 1 / 7, d, -1 / 5],
    .relu (o + 1), .affine (o + 2) (changed 4 4 2 d) #[1 / 9, 0, 0, -d], .add (o + 3) (o + 1),
    .relu (o + 4), .affine (o + 5) (changed 1 4 3 d) #[d]]
  net 0 0 ++ net 6 d ++ #[.affine 6 #[#[(0, -1)]] #[0], .add 12 13]

/-- The nodes of the copy with those of the network. -/
def twins : List (Nat × Nat) := (List.range 6).map fun i => (i + 1, i + 7)

/-- The claim that the outputs differ by at most `e` on the whole square. -/
def nearly (d e : Rat) (s : Rat := 1) : Query := ⟨pair d, #[-1, -1], #[1, 1], [([s], e)], []⟩

def plain : Tree := .ranges (.leaf [{}])

/- The difference of the networks is bounded by about the change of the weights, and not by the
width of the outputs. -/
#guard GraphFast.check (nearly (1 / 1000) (3 / 100)) plain twins &&
  GraphFast.check (nearly (1 / 1000) (3 / 100) (-1)) plain twins
#guard !GraphFast.check (nearly (1 / 1000) (3 / 10)) plain
/- What the check proves holds at the points of a grid, for any pairs, right or wrong. -/
#guard [twins, [(1, 7)], [(2, 8), (1, 7)], [(7, 1), (3, 9), (5, 11)],
    [(0, 7), (6, 12), (3, 40)]].all fun ps => [(1 : Rat), -1].all fun s =>
    let e := least fun e => GraphFast.check (nearly (1 / 50) e s) plain ps
    (List.range 25).all fun i =>
      let x : Array Rat := #[(i % 5 : Nat) / 2 - 1, (i / 5 : Nat) / 2 - 1]
      let y := (gBounds (pair (1 / 50)).toList x x).2
      decide (at0 y.1 0 = at0 y.2 0) && decide (s * at0 y.1 0 ≤ e)

/-! ### Several queries together -/

/-- A query of one claim of `any` on the first output. -/
def some1 (c d : Rat) : Query := { claim 10 0 with claims := [], any := [⟨[], [c], d, false⟩] }

/-- Whether several jobs pass together. -/
def jobs (qs : List GraphFast.Job) : Bool :=
  let ops := every.extract 0 10
  GraphFast.jobsOk exactA ops (tabOf ops) (GraphFast.frowsOf ops) {} qs

#guard
  let leaf : Tree := .leaf [{ weights := [1] }]
  let deep : Tree := .split 0 0 0 (.ranges leaf) (.split 0 1 (1 / 2) (.ranges leaf) (.ranges leaf))
  let flat : Tree := .split 0 0 0 (.ranges leaf) (.ranges leaf)
  let trees := [deep, flat, leaf, .ranges leaf]
  let need (s : Rat) (t : Tree) : Rat := least fun d => GraphFast.check (some1 s d) t
  let ds := trees.flatMap fun t => [(1 : Rat), -1].map fun s => (s, t, need s t)
  -- all together at their own bounds, and none with a bound that is a little too small
  jobs (ds.map fun q => (some1 q.1 q.2.2, q.2.1)) && (List.range ds.length).all fun i =>
    !jobs (ds.mapIdx fun j q => (some1 q.1 (q.2.2 - if i = j then 1 / 100 else 0), q.2.1))

end Englib.Tests.NetGraphFast
