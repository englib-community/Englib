/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.NeuralNetGraphProof.Meaning

/-!
# Tests: `net-graph-proof`, properties of network graphs by case splits

Each operation carried back (affine maps, ReLU, leaky ReLU, sums, max pooling, smooth activations)
on graphs small enough to check by hand; splits, ranges, claims of `anyOf`; and what is refused.
Checked when `Tests` is built: `#guard` fails the build if its Boolean is `false`.
-/

open Englib NeuralNet NeuralNet.GraphProof

namespace Englib.Tests.NetGraphProof

/- `leakyConst` is a true bound at every point of a grid, for any slopes. -/
#guard [0, 1 / 10, 1, 2, -1].all fun a => [-2, -1 / 3, 0, 1, 2].all fun A =>
  [-3, 0, 1 / 5, 1].all fun d => [(-1, 3), (-2, -1), (1, 2), (0, 1), (-1, 0)].all fun (l, u) =>
    (List.range 11).all fun i =>
      let z : Rat := l + (u - l) * i / 10
      decide (d * z + leakyConst a A d l u ≤ A * leakyR a z)

/-- A query on `[−1, 1]ⁿ`. -/
def onBox (n : Nat) (ops : List GOp) (c : List Rat) (d : Rat) : Query :=
  ⟨ops.toArray, Array.replicate n (-1), Array.replicate n 1, [(c, d)], []⟩
def here : Tree := .leaf [{}]

/- y = max(0, x₁ + x₂) + max(0, x₁ − x₂): at most 3 without a split, 2 with two. -/
def toy : List GOp :=
  [.affine 0 #[#[(0, 1), (1, 1)], #[(0, 1), (1, -1)]] #[0, 0], .relu 1,
    .affine 2 #[#[(0, 1), (1, 1)]] #[0]]
def tree : Tree := .split 1 0 0 here (.split 1 1 0 here here)
#guard check (onBox 2 toy [1] 3) here
#guard !check (onBox 2 toy [1] (299 / 100)) here
#guard check (onBox 2 toy [1] 2) tree
#guard !check (onBox 2 toy [1] (199 / 100)) tree
/- Given slopes are used, and never prove something false. -/
#guard check (onBox 2 toy [1] 4) (.leaf [{ slopes := #[[], [(0, 0), (1, 0)]] }])
#guard !check (onBox 2 toy [1] 3) (.leaf [{ slopes := #[[], [(0, 0), (1, 0)]] }])
#guard [-3, -1, 0, 1, 5].all fun d =>
  !check (onBox 2 toy [1] (19 / 10)) (.split 1 0 0 here (.leaf [{ slopes := #[[], [(1, d)]] }]))

/- A residual connection cancels exactly: x + (−x) = 0, which intervals do not see. -/
def skip : List GOp := [.affine 0 #[#[(0, -1)]] #[0], .add 0 1]
#guard (gBounds skip #[-1] #[1]).2 = (#[-2], #[2])
#guard check (onBox 1 skip [1] 0) here

/- `maxConst` is a true bound at every point of a grid, for any slopes. -/
#guard [-2, 0, 1].all fun A => [-1, 0, 1 / 2, 2].all fun d => [-1, 0, 1 / 3].all fun e =>
  (List.range 7).all fun i => (List.range 7).all fun j =>
    let x : Rat := -1 + i / 3
    let y : Rat := 2 * (j : Rat) / 6
    decide (d * x + e * y + maxConst #[-1, 0] #[1, 2] A [(0, d), (1, e)] ≤ A * max x y)

/- Max pooling: max(x₁, x₂) ≥ x₁, so x₁ − max ≤ 0. The line above it gives max ≤ (x₁ + x₂) / 2 + 1,
at most 2, and the factor 0 the greatest upper end, 1. An entry that dominates is exact. -/
def pool : List GOp := [.maxpool 0 #[#[0, 1]], .affine 0 #[#[(0, 1)]] #[0],
  .affine 1 #[#[(0, -1)]] #[0], .add 2 3]
#guard check (onBox 2 [.maxpool 0 #[#[0, 1]]] [1] 2) here
#guard !check (onBox 2 [.maxpool 0 #[#[0, 1]]] [1] 1) here
#guard check (onBox 2 [.maxpool 0 #[#[0, 1]]] [1] 1) (.leaf [{ slopes := #[[(0, 0)]] }])
#guard !check (onBox 2 [.maxpool 0 #[#[0, 1]]] [1] (9 / 10)) (.leaf [{ slopes := #[[(0, 0)]] }])
#guard check (onBox 2 pool [1] 0) here
#guard check ⟨pool.toArray, #[2, 0], #[3, 1], [([1], 0), ([-1], 0)], []⟩ (.leaf [{}, {}])

/- Leaky ReLU of slope 1/2, and |x| (slope −1): y ≤ 1, y ≥ −1/2, |x| ≥ 0 with a split. -/
#guard check (onBox 1 [.leaky 0 (1 / 2)] [1] 1) here
#guard check (onBox 1 [.leaky 0 (1 / 2)] [-1] (1 / 2)) here
#guard !check (onBox 1 [.leaky 0 (1 / 2)] [-1] (4 / 10)) here
#guard check (onBox 1 [.leaky 0 (-1)] [-1] 0) (.split 0 0 0 here here)

/- A smooth activation by its range, with the factor 0: σ(x) ≤ 74/100 on [−1, 1]. -/
def range1 : Tree := .leaf [{ slopes := #[[(0, 0)]] }]
#guard check (onBox 1 [.sigmoid 0] [1] (74 / 100)) range1
#guard !check (onBox 1 [.sigmoid 0] [1] (73 / 100)) range1

/- By its lines: tanh x − (4/5) x, at most 0.062 on [−1, 1], is shown to be at most 8/100, where the
range gives 76/100 + 4/5. It is not at most 6/100, whatever the splits. -/
def bend : List GOp := [.tanh 0, .affine 0 #[#[(0, -4 / 5)]] #[0], .add 1 2]
#guard check (onBox 1 bend [1] (8 / 100)) here
#guard !check (onBox 1 bend [1] (8 / 100)) range1
#guard !check (onBox 1 bend [1] (6 / 100)) (.split 0 0 0 here (.split 0 0 (1 / 2) here here))
/- On [−3, 0], x / 3 − tanh x is at most 0.44. The line shows 0.64, and two cases show 0.57: the
lines are computed again in each case. -/
def low3 : Query := ⟨#[.tanh 0, .affine 0 #[#[(0, 1 / 3)]] #[0], .affine 1 #[#[(0, -1)]] #[0],
  .add 2 3], #[-3], #[0], [([1], 6 / 10)], []⟩
#guard !check low3 here
#guard check low3 (.split 0 0 (-6 / 5) here here)

/- `sigConst` is a true bound at every point of a grid, for any slopes and points. -/
#guard [-1, 0, 1 / 10, 1 / 4, 1].all fun s => [-5, -1, 0, 2].all fun t =>
  [(-3, 2), (-2, -1), (1, 2), (0, 1), (-1, 0), (-1, 1)].all fun (l, u) =>
    (List.range 9).all fun i =>
      let z : Rat := l + (u - l) * i / 8
      decide (s * z + SmoothLine.sigConst s t l u ≤ sigHi z)

/- The ranges: max(0, |x| − 1/2) is at most 1/2, seen only with them. -/
def deep : List GOp := [.affine 0 #[#[(0, 1)], #[(0, -1)]] #[0, 0], .relu 1,
  .affine 2 #[#[(0, 1), (1, 1)]] #[-1 / 2], .relu 3]
#guard check (onBox 1 deep [1] (1 / 2)) (.ranges here)
#guard !check (onBox 1 deep [1] (1 / 2)) here

/- A graph that reads a later node is refused, and so is a sum of two sizes. -/
#guard !check (onBox 1 [.relu 2, .affine 1 #[#[(0, 0)]] #[0]] [1] 5) here
#guard !check (onBox 1 [.affine 0 #[#[(0, 1)], #[(0, 1)]] #[0, 0], .add 0 1] [1] 9) here

/- `any`: the clip of x to [0, 1] on [−1, 2] has y ≤ 1/2 or x ≥ 1/2. -/
def clip (s t : Bool) : Query :=
  ⟨#[.affine 0 #[#[(0, 1)], #[(0, 1)]] #[0, -1], .relu 1, .affine 2 #[#[(0, 1), (1, -1)]] #[0]],
    #[-1], #[2], [], [{ c := [1], d := 1 / 2, strict := s },
      { a := [-1], c := [], d := -1 / 2, strict := t }]⟩
def anyTree (w : List Rat) : Tree :=
  .split 1 0 0 (.leaf [{ weights := [1, 0] }]) (.leaf [{ weights := w }])
#guard check (clip false false) (anyTree [1, 1])
#guard check (clip true false) (anyTree [1, 1])
#guard !check (clip true true) (anyTree [1, 1])
#guard !check (clip false false) (anyTree [1, -1])
#guard !check (clip false false) (anyTree [0, 0])

/- In JSON: a 1 × 2 × 2 image, a convolution of ones, a ReLU. The sum of four pixels of [0, 1] minus
3 is at most 1. -/
def json (proof : String) (bound : String := "1") : String :=
  "{\"kind\":\"net-graph-proof\",\"nodes\":[{\"op\":\"conv2d\",\"channels\":1,\"height\":2,\
  \"width\":2,\"kernel\":[[[[1,1],[1,1]]]],\"bias\":[-3]},{\"op\":\"relu\"}],\
  \"inputLow\":[0,0,0,0],\"inputHigh\":[1,1,1,1],\"objective\":[1],\"bound\":" ++ bound ++
  ",\"proof\":[" ++ proof ++ "]}"
def why (s : String) : String :=
  match Cert.verifyGraphProofJson s with | .ok _ => "" | .error e => e
def mentions (s part : String) : Bool := ((why s).splitOn part).length > 1
#guard why (json "{\"backward\":[{}]}") == ""
def cut : String := "{\"split\":[1,0]},{\"backward\":[{}]},{\"backward\":[{}]}"
#guard why (json ("{\"ranges\":true}," ++ cut)) == ""
#guard Cert.refusalOutcome (why (json "{\"backward\":[{}]}" "0.9")) == "not-proved"
#guard mentions (json "{\"split\":[1,1]},{\"backward\":[{}]},{\"backward\":[{}]}") "no entry 1"
#guard mentions (json "{\"split\":[1,0]},{\"backward\":[{}]}") "is missing"
#guard mentions (json "{\"backward\":[{}]},{\"backward\":[{}]}") "after the end"
#guard mentions (json "{\"ranges\":false}") "give one of"
#guard mentions (json "{\"backward\":[{\"slopes\":[{\"op\":7,\"entries\":[],\"values\":[]}]}]}")
  "no operation 7"

/- The meaning, for every real input. -/
example (V : Cert.VerifiedGraphProof) (ha : V.Q.any = []) {x : Array ℝ}
    (hx : BoxA V.Q.lo V.Q.hi x) : ∀ cd ∈ V.Q.claims, dotR cd.1 (gEval V.Q.ops.toList x) ≤ cd.2 :=
  V.holds ha hx

end Englib.Tests.NetGraphProof
