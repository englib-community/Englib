/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.NeuralNetIntGraph.Meaning

/-!
# Tests: `quantized-graph-proof`, integer networks with convolutions

The requantisation laws on numbers worked out by hand, ties above all; the operations and their
lines on graphs small enough to run on every input; splits, ranges, clauses; and what is refused.
Checked when `Tests` is built: `#guard` fails the build if its Boolean is `false`.
-/

open Englib NeuralNet NeuralNet.IntGraph NeuralNet.Requant

namespace Englib.Tests.QuantizedGraph

/-! ### The laws -/

/-- What a law makes of some accumulators. -/
def runs (L : Law) (xs : List Int) : List Int := xs.map L.run
/-- The multiplier `1/2`, as `2^30 / 2^31`. -/
def half : Int := 2 ^ 30

/- The factor 1/2 at −3, −1, 1, 3, 5: ties to even for ONNX, ties up for one high product. -/
#guard runs (.onnxQLinear10 (1 / 2)) [-3, -1, 1, 3, 5] = [-2, 0, 0, 2, 2]
#guard runs (.ortFloat32v1_20 (1 / 2)) [-3, -1, 1, 3, 5] = [-2, 0, 0, 2, 2]
#guard runs (.xnnpackFloat32v2_18 (1 / 2)) [-3, -1, 1, 3, 5] = [-2, 0, 0, 2, 2]
#guard runs (.litertDouble2_18 half 0) [-3, -1, 1, 3, 5] = [-1, 0, 1, 2, 3]
#guard runs (.litertSingle2_18 half 0) [-3, -1, 1, 3, 5] = [-1, 0, 1, 2, 3]
/- The factor 1/4 at −2, −1, 1, 2, 6: two roundings give 1 for 1/4 (first 1/2, up to 1; then 1/2,
away from zero to 1), and −1 for −1/2, where one rounding gives 0. -/
#guard runs (.litertDouble2_18 half (-1)) [-2, -1, 1, 2, 6] = [-1, 0, 1, 1, 2]
#guard runs (.litertSingle2_18 half (-1)) [-2, -1, 1, 2, 6] = [0, 0, 0, 1, 2]
#guard runs (.cmsisDouble7_0 half (-1)) [-2, -1, 1, 2, 6] = [-1, 0, 1, 1, 2]
#guard runs (.cmsisSingle7_0 half (-1)) [-2, -1, 1, 2, 6] = [0, 0, 0, 1, 2]
/- A shift to the left: 3/4 · 4 = 3. -/
#guard runs (.litertDouble2_18 (3 * 2 ^ 29) 2) [-7, 5] = [-21, 15]
#guard runs (.cmsisSingle7_0 (3 * 2 ^ 29) 2) [-7, 5] = [-21, 15]
/- The average of 4 entries, ties away from zero. -/
#guard runs (.litertAverage2_18 4) [-6, -5, -2, -1, 0, 1, 2, 5, 6] = [-2, -1, -1, 0, 0, 0, 1, 1, 2]
/- `2^24 + 1` is not a `binary32` number: ONNX Runtime's kernel loses the last bit. -/
#guard (Law.ortFloat32v1_20 1).run (2 ^ 24 + 1) = 2 ^ 24
#guard (Law.onnxQLinear10 1).run (2 ^ 24 + 1) = 2 ^ 24 + 1

/-- One law of each kind, with factors near 1/3 or 1/100. -/
def laws : List Law := [.onnxQLinear10 (1 / 3), .ortFloat32v1_20 (11184811 / 2 ^ 25),
  .xnnpackFloat32v2_18 (11184811 / 2 ^ 25),
  .litertDouble2_18 1431655765 (-1), .litertSingle2_18 1431655765 (-1),
  .cmsisDouble7_0 1374389535 (-6), .cmsisSingle7_0 1374389535 (-6), .litertAverage2_18 9]

/- `Law.err` bounds the distance to the real factor, and results grow with the accumulator. -/
#guard laws.all fun L => L.valid && (List.range 401).all fun i =>
  let x : Int := (i : Int) * 7 - 1400
  let p := L.slope
  decide (((p.2 : Int) * L.run x - p.1 * x).natAbs ≤ L.err 1400) &&
    decide (L.run x ≤ L.run (x + 1)) && L.fits x
/- Parameters out of range. -/
#guard !(Law.litertDouble2_18 (2 ^ 31) 0).valid
#guard !(Law.litertSingle2_18 half 31).valid
#guard !(Law.onnxQLinear10 (-1)).valid
#guard !(Law.ortFloat32v1_20 (1 / 3)).valid
#guard !(Law.litertAverage2_18 0).valid
/- An accumulator that the left shift takes out of 32 bits. -/
#guard !(Law.litertDouble2_18 half 4).fits (2 ^ 28)
#guard (Law.litertDouble2_18 half 4).fits (2 ^ 27 - 1)

/-! ### Lines -/

/- `requantLine` and `clampLine` are true bounds at every integer, for any slopes. -/
#guard laws.all fun L => [-3 * unit, -unit / 5, 7, 2 * unit].all fun a =>
  [none, some 0, some (unit / 50), some (-unit)].all fun h =>
    [(-60, 45), (3, 9), (-1, 0), (10, 400)].all fun (l, u) =>
      let r := requantLine L (-5) l u a h
      (List.range (u - l + 1).toNat).all fun i =>
        let x := l + (i : Int)
        decide (r.1 * x + r.2 ≤ a * (-5 + L.run x))
#guard [-3 * unit, -unit / 5, 7, 2 * unit].all fun a =>
  [none, some 0, some (unit / 3), some (-unit)].all fun h =>
    [(-9, 9), (-9, 2), (0, 9), (0, 2), (-9, -5), (6, 9), (-9, -4), (5, 6)].all fun (l, u) =>
      let r := clampLine (-4) 5 l u a h
      (List.range (u - l + 1).toNat).all fun i =>
        let x := l + (i : Int)
        decide (r.1 * x + r.2 ≤ a * clampI (-4) 5 x)
/- Below a maximum, whatever the slopes, and with those of the checker. -/
#guard [-2 * unit, unit].all fun a =>
  let l := #[-3, 0, -5]
  let u := #[2, 1, 4]
  ([(0, unit), (1, -unit), (2, 0)] :: [poolSlopes l u a #[0, 1, 2]]).all fun ds =>
    ds.length ≠ 3 || (List.range 6).all fun i => (List.range 2).all fun j =>
      (List.range 10).all fun k =>
        let x : Array Int := #[-3 + i, j, -5 + k]
        decide ((ds.map fun p => p.2 * at0 x p.1).sum + maxConst l u a ds ≤
          a * gmaxI x #[0, 1, 2])

/-! ### Graphs -/

/-- A query on `[−8, 7]ⁿ`, with one inequality. -/
def onBox (n : Nat) (ops : List IOp) (c : List Int) (d : Int) : Query :=
  ⟨ops.toArray, Array.replicate n (-8), Array.replicate n 7, [[(c, d)]]⟩
def here : Tree := .leaf [{}]

/- A residual connection cancels exactly: x + (−x) = 0, which intervals do not see. -/
def skip : List IOp := [.lin 0 0 #[#[(0, -1)]] #[0] 32, .add 0 1 32]
#guard check (onBox 1 skip [1] 0) here
#guard !check (onBox 1 skip [1] (-1)) here

/-- `clamp(R(3 x₀ + 5 x₁ + 1 − 8)/8) + clamp(R(4 x₀ − 6 x₁)/8)`, then a second layer. -/
def net : List IOp :=
  [.lin 0 1 #[#[(0, 3), (1, 5)], #[(0, 4), (1, -6)]] #[1, 0] 32,
   .requant 1 #[.litertSingle2_18 half (-2), .litertDouble2_18 half (-2)] (-1),
   .clamp 2 (-1) 6,
   .lin 3 (-1) #[#[(0, 7), (1, 9)], #[(0, 5), (1, -5)]] #[0, 3] 32,
   .requant 4 #[.onnxQLinear10 (1 / 3), .onnxQLinear10 (1 / 5)] 2]
/-- The greatest value of `c · y` over the 256 inputs. -/
def top (c : List Int) : Int :=
  ((List.range 256).map fun i =>
    let y := out net.toArray #[(i / 16 : Nat) - 8, (i % 16 : Nat) - 8]
    c.getD 0 0 * at0 y 0 + c.getD 1 0 * at0 y 1).foldl max (-1000)
/-- Splits of the input box down to single inputs. -/
def points : Nat → Nat → Int → Int → (Nat → Tree) → Tree
  | 0, _, _, _, t => t 0
  | n + 1, j, l, u, t =>
    let m := (l + u) / 2
    .split 0 j m (points n j l m t) (points n j (m + 1) u t)
def all256 : Tree := points 4 0 (-8) 7 fun _ => points 4 1 (-8) 7 fun _ => here
/- Checked against a run on every input: the true maximum is proved, less than it never is. -/
#guard [[1, 0], [0, 1], [-1, 0], [1, -1], [1, 1]].all fun c =>
  check (onBox 2 net c (top c)) all256 && !check (onBox 2 net c (top c - 1)) all256
/- A few cases on the clamps are enough for a looser bound, and never prove a false one. -/
def cases : Tree :=
  .ranges (.split 2 0 (-1) (.split 2 1 (-1) here here) (.split 2 1 (-1) here here))
#guard check (onBox 2 net [1, 1] (top [1, 1] + 8)) cases
#guard !check (onBox 2 net [1, 1] (top [1, 1] - 1)) cases
/- Given slopes and parts never prove something false. -/
#guard [-2 * unit, 0, unit / 7, 3 * unit].all fun s => [-unit, 0, 5 * unit].all fun p =>
  !check (onBox 2 net [1, 1] (top [1, 1] - 1)) (.leaf [{
    slopes := #[[], [(0, s)], [(0, s), (1, -s)], [], [(1, s)]],
    parts := #[[], [(0, p)], [(0, p), (1, p)], [(1, p)]] }])

/- A part of a coefficient uses a split: where `x₀ ≥ 5` (node 1), `x₀ ≥ 5` helps the claim on the
output, which reads the input again. -/
def twice : List IOp := [.lin 0 0 #[#[(0, 1)]] #[0] 32, .clamp 1 (-8) 5,
  .lin 0 0 #[#[(0, -1)]] #[0] 32]
def used : Tree := .split 1 0 4 here (.leaf [{ parts := #[[], [(0, unit)]] }])
#guard check (onBox 1 twice [1] 8) used

/- Pooling: `max ≤ 7` by the greatest value of the maximum (a number given for it), where the line
through both entries shows less; `x₁ − max ≤ 0` with entry 1 in place of the maximum. -/
def given (v : Int) : Tree := .leaf [{ slopes := #[[(0, v * unit)]] }]
def pool : List IOp := [.pool 0 #[#[0, 1], #[1]], .lin 1 0 #[#[(0, -1), (1, 1)]] #[0] 32]
#guard check (onBox 2 [.pool 0 #[#[0, 1]]] [1] 7) (given 0)
#guard !check (onBox 2 [.pool 0 #[#[0, 1]]] [1] 7) here
#guard !check (onBox 2 [.pool 0 #[#[0, 1]]] [1] 6) (given 0)
#guard check (onBox 2 pool [1] 0) (given 1)
#guard !check (onBox 2 pool [1] 0) (given 0)
#guard !check (onBox 2 pool [1] 0) (given 2)

/- A clause: `|x| ≥ 1` fails at 0; on `[1, 7]` or `[−8, −1]` one of the two holds. -/
def one : List IOp := [.lin 0 0 #[#[(0, 1)]] #[0] 32]
def side (l u : Int) : Query := ⟨one.toArray, #[l], #[u], [[([1], -1), ([-1], -1)]]⟩
#guard check (side 1 7) (.leaf [{ weights := [0, 1] }])
#guard !check (side 0 7) (.leaf [{ weights := [0, 1] }])
#guard !check (side 0 0) (.leaf [{ weights := [0, 0] }])
#guard !check (side 1 7) (.leaf [{ weights := [1, -1] }])

/- Overflow: 127 · 128 · 4 fits 17 bits and a sign, not 16. -/
def sum4 (bits : Nat) : Query :=
  ⟨#[.lin 0 0 #[#[(0, 127), (1, 127), (2, -127), (3, 127)]] #[0] bits], Array.replicate 4 (-128),
    Array.replicate 4 127, [[([1], 65024)]]⟩
#guard check (sum4 17) here
#guard !check (sum4 16) here
/- It is the order of the sum that may overflow: the total is 0. -/
#guard !check ⟨#[.lin 0 0 #[#[(0, 127), (0, -127)]] #[0] 8], #[1], #[1], [[([1], 0)]]⟩ here
/- A graph that reads a later node, an entry that does not exist, or two sizes is refused. -/
#guard !check (onBox 1 [.clamp 2 0 1, .clamp 0 0 1] [1] 5) here
#guard !check (onBox 1 [.lin 0 3 #[#[(1, 1)]] #[0] 32] [1] 5) here
#guard !check (onBox 1 [.lin 0 0 #[#[(0, 1)], #[(0, 1)]] #[0, 0] 32, .add 0 1 32] [1] 90) here

/-! ### Certificates -/

/-- A 1 × 2 × 2 image, padded by one row above; a convolution of ones, a requantisation by 1/4, a
ReLU6. -/
def json (proof : String) (bound : String := "5") (nodes : String := "") : String :=
  "{\"kind\":\"quantized-graph-proof\",\"nodes\":[{\"op\":\"conv2d\",\"channels\":1,\"height\":2,\
  \"width\":2,\"padding\":[1,0,0,0],\"kernel\":[[[[1,1],[1,1]]]],\"bias\":[2],\"inputZero\":-3},\
  {\"op\":\"requantize\",\"law\":\"cmsis-nn-double-rounding-7.0\",\"multiplier\":[1073741824],\
  \"shift\":[-1],\"outputZero\":-1}," ++ nodes ++ "{\"op\":\"clamp\",\"min\":-1,\"max\":5}],\
  \"inputLow\":[-3,-3,-3,-3],\"inputHigh\":[3,3,3,3],\
  \"claims\":[{\"objective\":[1,0],\"bound\":" ++ bound ++ "}],\
  \"samples\":[{\"input\":[1,2,3,-3],\"output\":[2,4]}],\"proof\":[" ++ proof ++ "]}"
/- By hand: (4 + 5 + 2) / 4 = 2.75, and (4 + 5 + 6 + 0 + 2) / 4 = 4.25: high products 6 (5.5 up) and
9 (8.5 up), halves 3 and 5 (4.5 away from zero), less 1. -/
def why (s : String) : String :=
  match Cert.verifyIntGraphJson s with | .ok _ => "" | .error e => e
def mentions (s part : String) : Bool := ((why s).splitOn part).length > 1
def leaf : String := "{\"backward\":[{}]}"
#guard why (json leaf) == ""
#guard Cert.refusalOutcome (why (json leaf "2")) == "not-proved"
#guard mentions (json "{\"split\":[2,0],\"value\":1}") "is missing"
#guard mentions (json "{\"split\":[2,9],\"value\":1}") "no entry 9"
#guard mentions (json (leaf ++ "," ++ leaf)) "after the end"
#guard mentions (json leaf "5" "{\"op\":\"clamp\",\"min\":2,\"max\":1},") "below min"
#guard mentions (json leaf "5" "{\"op\":\"clamp\",\"min\":0,\"max\":1,\"size\":[1]},") "no field"
#guard mentions (json leaf "5" "{\"op\":\"clamp\",\"min\":3,\"max\":5},") "samples[0].output[0]"
#guard mentions (json leaf "5" "{\"op\":\"requantize\",\"law\":\"rounded\"},") "unknown law"
#guard mentions (json leaf "5" "{\"op\":\"scale\",\"factor\":1000000000},") "samples[0]"

end Englib.Tests.QuantizedGraph
