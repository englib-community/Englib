/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.NeuralNetGraphDeployed.Meaning
import Englib.Cert.Core.NeuralNetGraphProof.Meaning
import Englib.Cert.Core.NeuralNetSlopes.Meaning

/-!
# Tests: products, squares, exponentials, reciprocals, sines, cosines and softmax in network graphs

The planes and lines are true bounds on grids of points, for any slopes; small graphs whose greatest
output is known by hand; and what is refused. Checked when `Tests` is built: `#guard` fails the
build if its Boolean is `false`.
-/

open Englib NeuralNet NeuralNet.GraphProof

namespace Englib.Tests.NetGraphProducts

/-- Eleven points of an interval. -/
def grid (l u : Rat) : List Rat := (List.range 11).map fun i => l + (u - l) * i / 10

/-! ### Planes and lines on grids -/

#guard [-2, 0, 1 / 3, 1].all fun A => [-3, 0, 1 / 2, 2].all fun d => [-1, 0, 5 / 2].all fun e =>
  [(-1, 2), (1, 3), (-2, -1), (1, 1)].all fun (l, u) => [(-1, 1), (0, 2)].all fun (m, v) =>
    (grid l u).all fun x => (grid m v).all fun y =>
      decide (d * x + e * y + ProductLine.mulConst A d e l u m v ≤ A * (x * y))

/- The constant is reached: with the slopes of McCormick, at the corner. -/
#guard ProductLine.mulConst 1 0 (-1) (-1) 2 0 1 = 0

#guard [-2, 0, 1 / 3, 1].all fun A => [-3, 0, 1 / 2, 2].all fun d =>
  [(-1, 2), (1, 3), (-2, -1), (1, 1)].all fun (l, u) => (grid l u).all fun x =>
    decide (d * x + ProductLine.squareConst A d l u ≤ A * (x * x))

/-- Whether lines hold on a grid, for a function between `lo` and `hi`. -/
def around (r : SmoothLine.Lines) (lo hi : Rat → Rat) (l u : Rat) : Bool :=
  (grid l u).all fun z => decide (r.a * z + r.b ≤ hi z) && decide (lo z ≤ r.c * z + r.d)

#guard [(-1, 2), (1, 3), (-5, -1), (0, 0)].all fun (l, u) =>
  around (SmoothLine.expLines l u) expDn expUp l u
#guard [(1, 3), (-5, -1), (1 / 10, 4), (2, 2)].all fun (l, u) =>
  match SmoothLine.recipLines l u with
  | some r => around r (1 / ·) (1 / ·) l u
  | none => false
#guard (SmoothLine.recipLines (-1) 1).isNone && (SmoothLine.recipLines 0 1).isNone
#guard [(-1, 2), (0, 1 / 2), (-5, 5), (3, 3)].all fun (l, u) =>
  around (SmoothLine.sinLines l u) TrigBounds.sinLoQ TrigBounds.sinHiQ l u &&
    around (SmoothLine.cosLines l u) TrigBounds.cosLoQ TrigBounds.cosHiQ l u
/- The ranges are near the true ones: the sine on [0, 1] is in [0, 0.8415]. -/
#guard TrigLine.sinLow 0 1 ≤ 0 && -1 / 100 ≤ TrigLine.sinLow 0 1
#guard 8414 / 10000 ≤ TrigLine.sinHigh 0 1 && TrigLine.sinHigh 0 1 ≤ 85 / 100

/- The planes of a softmax of three entries, at the corners and the middle of a box. -/
#guard
  let l : Array Rat := #[-1, 0, 1 / 2]
  let u : Array Rat := #[1, 1, 3 / 2]
  let row := (softRows 3 l u).getD 0 #[]
  [-2, 1].all fun B => (List.range 3).all fun i =>
    let r := SoftmaxLine.plane row 0 i B (at0 (softLo l u) i) (at0 (softHi l u) i)
    [0, 1 / 2, 1].all fun a => [0, 1 / 2, 1].all fun b => [0, 1 / 2, 1].all fun c =>
      let x : Array Rat := #[-1 + 2 * a, b, 1 / 2 + c]
      let low := r.1 + (r.2.map fun p => p.2 * at0 x p.1).sum
      decide (low ≤ max (B * at0 (softLo x x) i) (B * at0 (softHi x x) i))

/-! ### Small graphs -/

/-- A query on a box. -/
def on (l u : List Rat) (ops : List GOp) (c : List Rat) (d : Rat) : Query :=
  ⟨ops.toArray, l.toArray, u.toArray, [(c, d)], []⟩
def here : Tree := .leaf [{}]
def with_ (sl : List (List (Nat × Rat))) : Tree := .leaf [{ slopes := sl.toArray }]

/- `x (1 − x)` on [0, 1] is at most 1/4; one plane shows 1/2, two cases 3/8; intervals
show 1. -/
def logistic : List GOp := [.affine 0 #[#[(0, -1)]] #[1], .mul 0 1]
#guard (gBounds logistic #[0] #[1]) = (true, #[0], #[1])
#guard check (on [0] [1] logistic [1] (1 / 2)) here
#guard !check (on [0] [1] logistic [1] (249 / 1000)) here
#guard check (on [0] [1] logistic [1] (3 / 8)) (.split 0 0 (1 / 2) (.ranges here) (.ranges here))
#guard !check (on [0] [1] logistic [1] (249 / 1000))
  (.split 0 0 (1 / 2) (.ranges here) (.ranges here))
/- Given slopes, keys 0 and 1: any numbers are true, some are of no use. -/
#guard [-3, 0, 1, 7].all fun d => [-2, 0, 5].all fun e =>
  !check (on [0] [1] logistic [1] (249 / 1000)) (with_ [[], [(0, d), (1, e)]])

/- A square with itself: `x²` is at least 0, which `x · x` does not show at once. -/
#guard check (on [-1] [1] [.square 0] [-1] 0) (with_ [[(0, 0)]])
#guard !check (on [-1] [1] [.mul 0 0] [-1] 0) here
/- `x² − 2 x` is at least −1. -/
#guard check (on [-1] [3] [.square 0, .affine 0 #[#[(0, -2)]] #[0], .add 1 2] [-1] 1) here

/- `e^x · e^(−x)` is 1, and `x · (1 / x)` too: within 1/100 on short intervals. -/
#guard check (on [0] [1 / 10] [.exp 0, .affine 0 #[#[(0, -1)]] #[0], .exp 2, .mul 1 3] [1]
  (101 / 100)) here
#guard check (on [1] [11 / 10] [.recip 0, .mul 0 1] [1] (101 / 100)) here
/- A reciprocal of an interval that holds 0 is refused. -/
#guard !check (on [-1] [1] [.recip 0] [1] 1000) here
#guard !check (on [0] [1] [.recip 0] [-1] 0) here
#guard check (on [-2] [-1] [.recip 0] [1] (-1 / 2)) (with_ [[(0, 0)]])

/- `sin² + cos²` is 1: within 1/100 on an eighth of a radian. -/
#guard check (on [1] [9 / 8] [.sin 0, .cos 0, .square 1, .square 2, .add 3 4] [1] (101 / 100)) here
#guard !check (on [1] [9 / 8] [.sin 0, .cos 0, .square 1, .square 2, .add 3 4] [1] (99 / 100)) here

/- Two equal rows of a softmax cancel with the planes, not with the ranges. -/
def twice : List GOp := [.affine 0 #[#[(0, 1)], #[], #[(0, 1)], #[]] #[0, 0, 0, 0], .softrows 1 2,
  .affine 2 #[#[(0, 1), (2, -1)]] #[0]]
#guard !check (on [-1 / 10] [1 / 10] twice [1] (1 / 100)) here
#guard check (on [-1 / 10] [1 / 10] twice [1] (1 / 100)) (with_ [[], [(0, 1), (2, 1)]])
/- The same with the factors in `ranges`, for a square that reads the difference. -/
def twice2 : Query := on [-1 / 10] [1 / 10] (twice ++ [.square 3]) [1] (1 / 1000)
#guard !check twice2 (.ranges here)
#guard check twice2 (.ranges here #[[], [(0, 1), (2, 1)], [], []])

/-! ### As run in floating point -/

def b32 : Prec := (Cert.fmtOfName false "binary32").elim default Prec.uniform
#guard checkF b32 {} (on [0] [1] logistic [1] (51 / 100)) here
#guard !checkF b32 {} (on [0] [1] logistic [1] (1 / 2)) here
#guard checkF b32 { exp := some 2 } (on [-1 / 10] [1 / 10] twice [1] (1 / 100))
  (with_ [[], [(0, 1), (2, 1)]])
/- Without a declared accuracy the softmax is refused; without the shift it has its box only. -/
#guard !checkF b32 {} (on [-1 / 10] [1 / 10] twice [1] 5) here
#guard !checkF b32 { exp := some 2, shift := false } (on [-1 / 10] [1 / 10] twice [1] (1 / 100))
  (with_ [[], [(0, 1), (2, 1)]])
#guard checkF b32 { sin := some 2 } (on [0] [1] [.sin 0] [1] 1) here
#guard !checkF b32 { cos := some 2 } (on [0] [1] [.sin 0] [1] 1) here

/-! ### Slopes -/

/- `x²` on [1, 2] increases by 2 to 4 times the step; `x · x` gives the same. -/
#guard (outSlopes [.square 0] #[1] #[2]) = (true, #[#[2]], #[#[4]])
#guard (outSlopes [.mul 0 0] #[1] #[2]) = (true, #[#[2]], #[#[4]])
#guard (outSlopes [.recip 0] #[1] #[2]) = (true, #[#[-1]], #[#[-1 / 4]])
#guard !(outSlopes [.softrows 0 1] #[1] #[2]).1

/-! ### In JSON -/

def json (nodes proof : String) (bound : String) : String :=
  "{\"kind\":\"net-graph-proof\",\"nodes\":[" ++ nodes ++ "],\"inputLow\":[0,1],\
  \"inputHigh\":[1,2],\"objective\":[1,0],\"bound\":" ++ bound ++ ",\"proof\":[" ++ proof ++ "]}"
def why (s : String) : String :=
  match Cert.verifyGraphProofJson s with | .ok _ => "" | .error e => e
def mentions (s part : String) : Bool := ((why s).splitOn part).length > 1
def leaf : String := "{\"backward\":[{}]}"
#guard why (json "{\"op\":\"softmax\",\"row\":2}" leaf "1") == ""
#guard mentions (json "{\"op\":\"softmax\",\"row\":3}" leaf "1") "does not divide"
#guard mentions (json "{\"op\":\"softmax\",\"row\":0}" leaf "1") "does not divide"
#guard mentions (json "{\"op\":\"reciprocal\"}" leaf "9") "holds 0"
#guard mentions (json "{\"op\":\"mul\",\"inputs\":[0]}" leaf "9") "two nodes"
#guard mentions (json "{\"op\":\"mul\",\"inputs\":[0,3]}" leaf "9") "not before it"
#guard why (json "{\"op\":\"mul\",\"inputs\":[0,0]}" leaf "2") == ""
#guard why (json "{\"op\":\"softmax\"}"
  ("{\"ranges\":true,\"slopes\":[{\"op\":0,\"entries\":[0,1],\"values\":[1,1]}]}," ++ leaf)
    "1") == ""
#guard mentions (json "{\"op\":\"softmax\"}"
  ("{\"ranges\":true,\"slopes\":[{\"op\":7,\"entries\":[0],\"values\":[1]}]}," ++ leaf) "1")
  "no operation 7"

/-- The theorem behind the kind covers the new operations: the network's value is that over the
real numbers. -/
example (V : Cert.VerifiedGraphProof) (ha : V.Q.any = []) {x : Array ℝ}
    (hx : BoxA V.Q.lo V.Q.hi x) :
    ∀ cd ∈ V.Q.claims, dotR cd.1 (gEval V.Q.ops.toList x) ≤ cd.2 := GraphFast.sound_all V.ok ha hx

end Englib.Tests.NetGraphProducts
