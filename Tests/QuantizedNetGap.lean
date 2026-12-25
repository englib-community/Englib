/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.NeuralNetQuantGap

/-!
# Tests: `quantized-net-gap`, a quantised network against its reference

A one-input network `x ↦ max(0, x)` quantised to int8: the least claim the checker computes is
accepted and a smaller one refused, and a coarser hidden scale gives a larger gap. Then the
rounding errors, the JSON fields, and the example certificates of
`examples/python/quantized_net_gap.py` (an int8 network 2-32-32-1 against its binary32
reference): the gap proved is accepted, half of it and `0` are refused.
-/

open Englib Englib.NeuralNet Englib.Cert Englib.Run

/-- The input of the small network: scale `1/127`, zero point `0`, int8. -/
def qgIn : QInput := ⟨1 / 127, 0, -128, 127⟩

/-- `x ↦ max(0, x)` on `[-1, 1]`, quantised with the hidden scale `s` (`1/255` spans `[0, 1]`
from the zero point `−128`): weights `127` (scale `1/127`), output scale `1/127`. -/
def qgNet (s : Rat) : List QGLayer :=
  [⟨⟨[[127]], [0], 0, [(1 / 127) * (1 / 127) / s], -128, -128, 127⟩, s, ⟨[[1]], [0]⟩⟩,
   ⟨⟨[[127]], [0], -128, [s * (1 / 127) / (1 / 127)], 0, -128, 127⟩, 1 / 127, ⟨[[1]], [0]⟩⟩]

/-- The greatest gap of the first output over the cells of `[-1, 1]` split in `k`. -/
def qgGapOf (R : QRound) (s : Rat) (k : Nat) : Rat :=
  ((cells [-1] [1] [k]).map fun c =>
    ((qgGaps R (qgNet s) qgIn.s qgIn.z c.1 c.2 (inGap R qgIn c.1 c.2)).2.headD 0)).foldl max 0

-- the rounding errors: half a step to nearest, a step for the directed roundings
#guard QRound.err .tiesToEven = 1 / 2 ∧ QRound.err .floor = 1
-- every layer meets its conditions on every cell
#guard (cells [-1] [1] [4]).all fun c =>
  (qgGaps .tiesAway (qgNet (1 / 255)) qgIn.s qgIn.z c.1 c.2 (inGap .tiesAway qgIn c.1 c.2)).1

-- the least claim is accepted; a smaller one, and the gap 0, are refused
#guard decide (QuantGapCheck .tiesAway (2 ^ 31 - 1) qgIn (qgNet (1 / 255)) [-1] [1] [4]
  [qgGapOf .tiesAway (1 / 255) 4])
#guard !decide (QuantGapCheck .tiesAway (2 ^ 31 - 1) qgIn (qgNet (1 / 255)) [-1] [1] [4]
  [qgGapOf .tiesAway (1 / 255) 4 - 1 / 2 ^ 70])
#guard !decide (QuantGapCheck .tiesAway (2 ^ 31 - 1) qgIn (qgNet (1 / 255)) [-1] [1] [4] [0])
-- a claim of the wrong length is refused
#guard !decide (QuantGapCheck .tiesAway (2 ^ 31 - 1) qgIn (qgNet (1 / 255)) [-1] [1] [4]
  [1, 1])
-- 8-bit accumulators are too small: 127 · 255 may be reached
#guard !decide (QuantGapCheck .tiesAway (2 ^ 7 - 1) qgIn (qgNet (1 / 255)) [-1] [1] [4] [1])

-- a coarser hidden scale (twice the step) gives a larger gap; directed rounding too
#guard qgGapOf .tiesAway (1 / 255) 4 < qgGapOf .tiesAway (2 / 255) 4
#guard qgGapOf .tiesAway (1 / 255) 4 < qgGapOf .floor (1 / 255) 4
-- about a step and a half of the output (1/127): the input, hidden and output roundings
#guard 1 / 127 < qgGapOf .tiesAway (1 / 255) 4 ∧ qgGapOf .tiesAway (1 / 255) 4 < 3 / 127

/-- A certificate for `qgNet (1/255)` with the given fields and gap. -/
def qgJson (fields gap : String) : String :=
  "{\"kind\":\"quantized-net-gap\",\"rounding\":\"tiesAway\"," ++ fields ++
  "\"inputScale\":\"1/127\",\"inputMin\":-128,\"inputMax\":127," ++
  "\"layers\":[{\"weights\":[[127]],\"bias\":[0],\"inputZero\":0," ++
  "\"multiplier\":[\"255/16129\"],\"outputZero\":-128,\"outputMin\":-128,\"outputMax\":127}," ++
  "{\"weights\":[[127]],\"bias\":[0],\"inputZero\":-128,\"multiplier\":[\"1/255\"]," ++
  "\"outputZero\":0,\"outputMin\":-128,\"outputMax\":127}]," ++
  "\"outputScales\":[\"1/255\",\"1/127\"]," ++
  "\"reference\":[{\"weights\":[[1]],\"bias\":[0]},{\"weights\":[[1]],\"bias\":[0]}]," ++
  "\"inputLow\":[-1],\"inputHigh\":[1],\"splits\":[4],\"gap\":" ++ gap ++ "}"

#guard (verifyQuantGapJson (qgJson "" "[0.02]")).toOption.isSome
#guard (verifyQuantGapJson (qgJson "\"inputZero\":0,\"accumulatorBits\":16," "[0.02]")
  ).toOption.isSome
#guard (verifyQuantGapJson (qgJson "" "[0.005]")).toOption.isNone
#guard (verifyQuantGapJson (qgJson "" "[0]")).toOption.isNone
-- shapes, names, zero points and scales
#guard (verifyQuantGapJson (qgJson "" "[0.02, 0.02]")).toOption.isNone
#guard (verifyQuantGapJson ((qgJson "" "[0.02]").replace "tiesAway" "nearest")).toOption.isNone
#guard (verifyQuantGapJson (qgJson "\"inputZero\":3," "[0.02]")).toOption.isNone
#guard (verifyQuantGapJson ((qgJson "" "[0.02]").replace "[\"1/255\",\"1/127\"]"
  "[\"1/255\"]")).toOption.isNone
#guard (verifyQuantGapJson ((qgJson "" "[0.02]").replace "[\"1/255\",\"1/127\"]"
  "[\"-1/255\",\"1/127\"]")).toOption.isNone
#guard (verifyQuantGapJson ((qgJson "" "[0.02]").replace
  "{\"weights\":[[1]],\"bias\":[0]},{" "{\"weights\":[[1, 2]],\"bias\":[0]},{")).toOption.isNone
#guard (verifyQuantGapJson ((qgJson "" "[0.02]").replace "quantized-net-gap"
  "quantized-net-bounds")).toOption.isNone

-- the reasons given for a refusal: a gap too small; a hidden layer without fused ReLU
#guard match verifyQuantGapJson (qgJson "" "[0.005]") with
  | .error e => e.startsWith "gap[0]: the propagated gap"
  | .ok _ => false
#guard match verifyQuantGapJson ((qgJson "" "[0.02]").replace
    "\"outputZero\":-128,\"outputMin\":-128" "\"outputZero\":-100,\"outputMin\":-128") with
  | .error e => e.startsWith "layers[0].outputMin"
  | .ok _ => false

-- the example certificates: a gap proved for an int8 network 2-32-32-1 against its binary32
-- reference (valid), half of it (refused); and the gap 0 (refused)
#eval show IO Unit from do
  let dir := "examples/certificates/"
  let good ← IO.FS.readFile (dir ++ "valid_quantized_net_gap_int8.json")
  let bad ← IO.FS.readFile (dir ++ "invalid_quantized_net_gap_int8_tight.json")
  match verifyQuantGapJson good with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"valid example refused: {e}")
  match verifyQuantGapJson bad with
  | .ok _ => throw (IO.userError "invalid example accepted")
  | .error e =>
    unless e.startsWith "gap[0]: the propagated gap" do
      throw (IO.userError s!"invalid example refused for another reason: {e}")
  -- the gap 0, and the gap of the producer less 2^(−70) (it computes the checker's gap
  -- exactly), are refused
  let j ← IO.ofExcept (Json.parse good)
  let c ← IO.ofExcept (fromJson? (α := QuantGapLit) j)
  let g := c.gap[0]!.toRat - 1 / 2 ^ 70
  for G in [(⟨0, 1⟩ : RatLit), ⟨g.num, g.den⟩] do
    match verifyQuantGap { c with gap := #[G] } with
    | .ok _ => throw (IO.userError s!"gap {G.toRat} accepted for the int8 network")
    | .error _ => pure ()
