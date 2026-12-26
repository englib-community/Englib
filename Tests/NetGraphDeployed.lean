/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.NeuralNetGraphDeployed.Meaning

/-!
# Tests: `net-graph-deployed`, properties of network graphs as run in floating point

The bounds on the grid, the rounding errors carried back, and what they refuse, on graphs small
enough to check by hand. Checked when `Tests` is built.
-/

open Englib NeuralNet NeuralNet.GraphProof

namespace Englib.Tests.NetGraphDeployed

/- Rounding on a grid goes outward, for numbers of both signs. -/
#guard dn 3 (7 / 10) = 5 && up 3 (7 / 10) = 6 && dn 3 (-7 / 10) = -6 && up 3 (-7 / 10) = -5
#guard dn 3 (3 / 8) = 3 && up 3 (3 / 8) = 3

/- The bounds of a row: 1/3 x₀ − x₁ + 1/7 on [−1, 2] × [0, 1] lies in [−4/3 + 1/7, 2/3 + 1/7], and
its terms add up to at most 2/3 + 1 + 1/7, up to the grid. -/
def row : GOp := .affine 0 #[#[(0, 1 / 3), (1, -1)]] #[1 / 7]
def b3 : Int × Int × Int := (affineBounds (intRows row) #[1 / 7] #[-1, 0] #[2, 1]).getD 0 default
def near (q r : Rat) : Bool := decide (q ≤ r) && decide (r - q < 1 / 2 ^ 70)
#guard near (ofGrid b3.1) (-4 / 3 + 1 / 7) && near (2 / 3 + 1 / 7) (ofGrid b3.2.1)
#guard near (5 / 3 + 1 / 7) (ofGrid b3.2.2)

/-- The unit roundoff of `binary16`, and formats. -/
def u16 : Rat := 1 / 2048
def b16 : Prec := (Cert.fmtOfName false "binary16").elim default Prec.uniform
def onBox (n : Nat) (ops : List GOp) (c : List Rat) (d : Rat) : Query :=
  ⟨ops.toArray, Array.replicate n (-1), Array.replicate n 1, [(c, d)], []⟩
def here : Tree := .leaf [{}]
def ok (ops : List GOp) (c : List Rat) (d : Rat) (t : Tree := here) : Bool :=
  checkF b16 {} (onBox 2 ops c d) t

/- y = x₀ + x₁: at most 2 exactly, more with the rounding of two products and two sums. -/
def sum2 : List GOp := [.affine 0 #[#[(0, 1), (1, 1)]] #[0]]
#guard check (onBox 2 sum2 [1] 2) here
#guard !ok sum2 [1] 2
#guard !ok sum2 [1] (2 + 2 * u16)
#guard ok sum2 [1] (2 + 8 * u16)

/- An error goes through a residual connection with its real coefficient: with z = x₀ + x₁ as
computed, z + (−z) is the rounding of the second branch only, much less than two errors of z. -/
def skip : List GOp := [.affine 0 #[#[(0, 100), (1, 100)]] #[0], .affine 1 #[#[(0, -1)]] #[0],
  .add 1 2]
#guard check (onBox 2 skip [1] 0) here
#guard !ok skip [1] 0
#guard ok skip [1] (3 / 2)
#guard (gBoundsF b16 {} skip #[-1, -1] #[1, 1]).2.2.getD 0 0 > 399

/- The errors are bounded again in narrower boxes: a tenth of the box, a tenth of the error. -/
def err0 (hi : Rat) : Rat :=
  let ops : Array GOp := #[.affine 0 #[#[(0, 1000)]] #[0]]
  let s := (forward (arithF b16 {}) ops (tabOf ops) #[-1] #[1] 1).getD default
  let r := again (arithF b16 {}) ops (tabOf ops) { s with bs := narrow s.bs 0 0 (-hi, hi) } 0
  ofGrid (at0 (r.er.getD 0 #[]) 0)
#guard 1000 * u16 < err0 1 && err0 1 < 3000 * u16
#guard err0 (1 / 10) < err0 1 / 9

/- An overflow is refused: 60000 + 60000 is above the largest number of `binary16`. -/
#guard !ok [.affine 0 #[#[(0, 60000), (1, 60000)]] #[0]] [1] 1000000
/- So is a tanh whose library declares no accuracy. -/
#guard !ok [.tanh 0] [1, 0] 5
def range1 : Tree := .leaf [{ slopes := #[[(0, 0)]] }]
#guard checkF b16 { tanh := some 2 } (onBox 2 [.tanh 0] [1, 0] (77 / 100)) range1

/- The lines of a tanh as run: tanh x − (4/5) x is at most 8/100 on [−1, 1], with the error of the
library and those of the product and the sum. A poor library does not show it. -/
def bend : List GOp := [.tanh 0, .affine 0 #[#[(0, -4 / 5)], #[(1, -4 / 5)]] #[0, 0], .add 1 2]
#guard checkF b16 { tanh := some 2 } (onBox 2 bend [1, 0] (8 / 100)) here
#guard !checkF b16 { tanh := some 40 } (onBox 2 bend [1, 0] (8 / 100)) here
#guard !checkF b16 {} (onBox 2 bend [1, 0] 1) here

/- In JSON. -/
def json (format : String) (bound : String) (more : String := "") : String :=
  "{\"kind\":\"net-graph-deployed\",\"format\":\"" ++ format ++ "\"," ++ more ++
  "\"nodes\":[{\"op\":\"conv2d\",\"channels\":1,\"height\":2,\
  \"width\":2,\"kernel\":[[[[1,1],[1,1]]]],\"bias\":[-3]},{\"op\":\"relu\"}],\
  \"inputLow\":[0,0,0,0],\"inputHigh\":[1,1,1,1],\"objective\":[1],\"bound\":" ++ bound ++
  ",\"proof\":[{\"ranges\":true},{\"backward\":[{}]}]}"
def why (s : String) : String :=
  match Cert.verifyGraphDeployedJson s with | .ok _ => "" | .error e => e
def mentions (s part : String) : Bool := ((why s).splitOn part).length > 1
#guard why (json "binary32" "1.00001") == ""
#guard Cert.refusalOutcome (why (json "binary32" "1")) == "not-proved"
#guard Cert.refusalOutcome (why (json "binary16" "1.00001")) == "not-proved"
#guard why (json "binary16" "1.02") == ""
#guard why (json "binary32" "1.02" "\"products\":\"exact\",\"output\":\"bfloat16\",") ==
  why (json "binary32" "1.02" "\"output\":\"bfloat16\",")
#guard mentions (json "binary17" "2") "format: expected"

/- The meaning, for every output the network may compute. -/
example (V : Cert.VerifiedGraphDeployed) (ha : V.Q.any = []) {x y : Array ℚ}
    (hx : BoxQ V.Q.lo V.Q.hi x) (hy : GEvalF V.P V.L V.Q.ops.toList x y) :
    ∀ cd ∈ V.Q.claims, dotR cd.1 (castA y) ≤ cd.2 :=
  V.holds ha hx hy

end Englib.Tests.NetGraphDeployed
