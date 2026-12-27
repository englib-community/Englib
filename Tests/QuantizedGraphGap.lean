/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.NeuralNetQuantGap
import Englib.Cert.Core.NeuralNetQuantGapGraph.Meaning

/-!
# Tests: `quantized-net-gap` for an integer network graph

A network with one input, `x ↦ max(0, x)` with a residual addition, small enough to write down: the
gap that the checker finds is close to the sum of the roundings, claims below it are refused, and so
are wrong scales, wrong nodes and fields of the other form. Then the example certificates of
`examples/python/integer_cnn_gap.py`.
-/

open Englib NeuralNet Englib.Cert Englib.Run
open Englib.NeuralNet.QuantGapGraph

namespace Englib.Tests.QuantizedGraphGap

/-- The integer network `x ↦ relu x + x` at the scales `1/100` (input, activation) and `1/50`. -/
def nodes : String :=
  "\"nodes\":[{\"op\":\"dense\",\"weights\":[[100]],\"bias\":[0]}," ++
  "{\"op\":\"requantize\",\"law\":\"onnx-qlinear-10\",\"multiplier\":[0.01],\"outputZero\":0}," ++
  "{\"op\":\"clamp\",\"min\":0,\"max\":127}," ++
  "{\"op\":\"add\",\"inputs\":[0,3]}," ++
  "{\"op\":\"requantize\",\"law\":\"onnx-qlinear-10\",\"multiplier\":[0.5]}," ++
  "{\"op\":\"clamp\",\"min\":-128,\"max\":127}]"

/-- The original network, and the tensors with the given scale of the activation. -/
def others (scale : String) : String :=
  "\"reference\":[{\"op\":\"dense\",\"weights\":[[1]],\"bias\":[0]},{\"op\":\"relu\"}," ++
  "{\"op\":\"add\",\"inputs\":[0,2]}]," ++
  "\"tensors\":[{\"reference\":2,\"node\":3,\"scale\":" ++ scale ++ ",\"zero\":0}," ++
  "{\"reference\":3,\"node\":6,\"scale\":0.02,\"zero\":0}]"

/-- A certificate for inputs up to `top`, with some more fields. -/
def cert (more : String) (top := "1") (scale := "0.01") : String :=
  "{\"kind\":\"quantized-net-gap\",\"inputScale\":0.01,\"inputZero\":0,\"inputMin\":-128," ++
  "\"inputMax\":127," ++ nodes ++ "," ++ others scale ++
  ",\"inputLow\":[-1],\"inputHigh\":[" ++ top ++ "]," ++ more ++ "}"

/-- Whether a certificate is accepted. -/
def ok (s : String) : Bool :=
  (Json.parse s >>= verifyNetGapOfJson).toOption.isSome

/-- Why it is refused. -/
def why (s : String) : String :=
  match Json.parse s >>= verifyNetGapOfJson with
  | .ok _ => ""
  | .error e => e

/- The roundings: 1/2 step of the input (twice, by the two ways), 1/2 of the activation, 1/2 of the
output: 0.005 + 0.005 + 0.005 + 0.01. -/
#guard ok (cert "\"gap\":[0.02501]")
#guard !ok (cert "\"gap\":[0.0245]")
#guard (why (cert "\"gap\":[0.0245]")).startsWith "not proved: gap[0]: the checker finds 0.025"
/- An input beyond the range of its type is cut: 1.5 at 1.27, twice in the output. -/
#guard !ok (cert "\"gap\":[0.45]" (top := "1.5"))
#guard ok (cert "\"gap\":[0.5]" (top := "1.5"))
/- A smaller error of the input gives a smaller gap. -/
#guard ok (cert "\"inputError\":0,\"gap\":[0.01501]")
/- A split box, with the claims at each leaf. -/
#guard ok (cert ("\"gap\":[0.02501],\"proof\":[{\"split\":[0,0]},{\"ranges\":true}," ++
  "{\"backward\":[{},{}]},{\"ranges\":true},{\"backward\":[{},{}]}]"))
#guard !ok (cert "\"gap\":[0.02501],\"proof\":[{\"ranges\":true},{\"backward\":[{}]}]")
/- What the runtime gave. -/
#guard ok (cert "\"gap\":[0.1],\"samples\":[{\"input\":[7],\"output\":[7]}]")
#guard !ok (cert "\"gap\":[0.1],\"samples\":[{\"input\":[7],\"output\":[6]}]")
/- The scale of a tensor inside is no part of the claim: a wrong one only gives weaker bounds. That
of the output is. -/
#guard ok (cert "\"gap\":[1]" (scale := "0.02"))
#guard !ok ((cert "\"gap\":[1]").replace "\"scale\":0.02" "\"scale\":0.04")
/- Refused: no claim, a gap too many, a margin of the same output twice, fields of the other form,
a field that the operation does not have. -/
#guard !ok (cert "\"name\":\"none\"")
#guard !ok (cert "\"gap\":[1,1]")
#guard !ok (cert "\"gap\":[1],\"margins\":[{\"class\":0,\"other\":0,\"bound\":1}]")
#guard !ok (cert "\"gap\":[1],\"splits\":[2]")
#guard !ok ((cert "\"gap\":[1]").replace "\"min\":0" "\"min\":0,\"factor\":2")
#guard !ok ((cert "\"gap\":[1]").replace "\"node\":6" "\"node\":5")
#guard !ok ((cert "\"gap\":[1]").replace "\"inputScale\":0.01" "\"inputScale\":0")
/- A 16-bit accumulator holds 128 · 100, an 8-bit one does not. -/
#guard ok ((cert "\"gap\":[1]").replace "\"bias\":[0]},{\"op\":\"req"
  "\"bias\":[0],\"accumulatorBits\":16},{\"op\":\"req")
#guard (why ((cert "\"gap\":[1]").replace "\"bias\":[0]},{\"op\":\"req"
  "\"bias\":[0],\"accumulatorBits\":8},{\"op\":\"req")).startsWith "nodes[0]: the accumulator"

/- What a verified certificate says, for any real input and any integers that it is quantised to. -/
example (V : VerifiedQuantGapGraph) {x : Array ℝ} (hx : BoxA V.Q.lo V.Q.hi x) {q : Array ℤ}
    (hq : Quantised V.Q x q) {k : ℕ} (hk : k < V.gap.length) :
    |at0 (V.Q.real q) k - at0 (gEval V.Q.ref.toList x) k| ≤ (V.gap.getD k 0 : ℚ) :=
  V.near hx hq hk

#eval show IO Unit from do
  let dir := "examples/certificates/"
  let read (name : String) : IO String := IO.FS.readFile (dir ++ name ++ ".json")
  unless ok (← read "valid_quantized_net_gap_cnn") do
    throw (IO.userError "valid example refused")
  for name in ["tight", "zero", "wide"] do
    let w := why (← read ("invalid_quantized_net_gap_cnn_" ++ name))
    unless w.startsWith "not proved: gap[" do
      throw (IO.userError s!"invalid example {name}: {w}")

end Englib.Tests.QuantizedGraphGap
