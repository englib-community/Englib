/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.NeuralNetFloatGap

/-!
# Tests: `relu-float-gap`, a network in floating point against its exact twin

The gaps of a small network run in `binary16`, `binary32` and `binary64`: the least claim the
checker computes is accepted, a smaller one and `0` are refused, and the gap shrinks with the
precision. Then ReLU removing the gap of a row that stays below `0`, the JSON fields, and the
example certificates of `examples/python/relu_float_gap.py`.
-/

open Englib Englib.Float Englib.NeuralNet Englib.Cert

/-- `max(0, x) − max(0, x − 1)`, the input clipped to [0, 1]. -/
def gapClip : List Layer := [⟨[[1], [1]], [0, -1]⟩, ⟨[[1, -1]], [0]⟩]

/-- The precisions of one format throughout. -/
def gapPrec (s : String) : Prec := .uniform ((fmtOfName false s).getD default)

/-- The greatest gap of the first output over the cells of `[l, u]` split in `k`. -/
def gapOf (P : Prec) (net : List Layer) (l u : List Rat) (k : Nat) : Rat :=
  ((cells l u [k]).map fun c => ((gaps P net c.1 c.2 (zeros c.1)).2.headD 0)).foldl max 0

-- every row meets its conditions, in each format, on every cell
#guard (cells [-1] [2] [3]).all fun c => (gaps (gapPrec "binary16") gapClip c.1 c.2
  (zeros c.1)).1

-- the gap shrinks with the precision: binary16 > binary32 > binary64 > 0
#guard gapOf (gapPrec "binary64") gapClip [-1] [2] 3 < gapOf (gapPrec "binary32") gapClip [-1]
  [2] 3
#guard gapOf (gapPrec "binary32") gapClip [-1] [2] 3 < gapOf (gapPrec "binary16") gapClip [-1]
  [2] 3
#guard 0 < gapOf (gapPrec "binary64") gapClip [-1] [2] 3
-- binary16 (u = 2^(−11)): about 0.0093, the value of `relu_float_gap` in Python; binary64
-- below 1e-14
#guard gapOf (gapPrec "binary16") gapClip [-1] [2] 3 =
  10969380441491362419 / 1180591620717411303424
#guard gapOf (gapPrec "binary64") gapClip [-1] [2] 3 < 1 / 10 ^ 14

-- the least claim is accepted; a smaller one, and the gap 0, are refused
#guard decide (ReluFloatGapCheck (gapPrec "binary16") gapClip [-1] [2] [3]
  [gapOf (gapPrec "binary16") gapClip [-1] [2] 3])
#guard !decide (ReluFloatGapCheck (gapPrec "binary16") gapClip [-1] [2] [3]
  [gapOf (gapPrec "binary16") gapClip [-1] [2] 3 - 1 / 2 ^ 80])
#guard !decide (ReluFloatGapCheck (gapPrec "binary16") gapClip [-1] [2] [3] [0])
-- a claim of the wrong length is refused
#guard !decide (ReluFloatGapCheck (gapPrec "binary16") gapClip [-1] [2] [3] [1, 1])

-- ReLU: a row whose exact value is at most −4 and whose gap is 0.01 has no gap after ReLU; a
-- row at most 0.005 keeps 0.005 + 0.01 at most; elsewhere the gap is kept
#guard reluGap [-4, 1 / 200, 3] [1 / 100, 1 / 100, 1 / 100] = [0, 1 / 100, 1 / 100]
#guard reluGap [-1 / 200] [1 / 100] = [1 / 200]
-- a neuron that is always off: the second layer reads zeros both ways, and its gap is that of
-- a bias added in binary16 (none: `0 + 0` is exact, only the absolute error `eta` is counted)
#guard gapOf (gapPrec "binary16") [⟨[[1]], [-5]⟩, ⟨[[1]], [0]⟩] [0] [1] 1 < 1 / 10 ^ 6

/-- A certificate for `gapClip` with the given fields and gap. -/
def gapJson (fields gap : String) : String :=
  "{\"kind\":\"relu-float-gap\"," ++ fields ++
  "\"layers\":[{\"weights\":[[1],[1]],\"bias\":[0,-1]}," ++
  "{\"weights\":[[1,-1]],\"bias\":[0]}],\"inputLow\":[-1],\"inputHigh\":[2],\"splits\":[3]," ++
  "\"gap\":" ++ gap ++ "}"

#guard (verifyReluFloatGapJson (gapJson "\"format\":\"binary16\"," "[0.01]")).toOption.isSome
#guard (verifyReluFloatGapJson (gapJson "\"format\":\"binary16\"," "[0.009]")).toOption.isNone
#guard (verifyReluFloatGapJson (gapJson "\"format\":\"binary16\"," "[0]")).toOption.isNone
#guard (verifyReluFloatGapJson (gapJson "\"format\":\"binary64\"," "[1e-14]")).toOption.isSome
#guard (verifyReluFloatGapJson (gapJson "\"format\":\"binary32\"," "[1e-14]")).toOption.isNone
-- mixed precision: exact products, sums in binary32, outputs rounded to binary16
#guard (verifyReluFloatGapJson (gapJson ("\"format\":\"binary32\",\"products\":\"exact\"," ++
  "\"output\":\"binary16\",\"subnormals\":\"flush\",") "[0.01]")).toOption.isSome
-- shapes and names
#guard (verifyReluFloatGapJson (gapJson "\"format\":\"binary16\"," "[0.01, 0.01]")).toOption.isNone
#guard (verifyReluFloatGapJson (gapJson "\"format\":\"binary8\"," "[0.01]")).toOption.isNone
#guard (verifyReluFloatGapJson
  ((gapJson "\"format\":\"binary16\"," "[0.01]").replace "relu-float-gap" "relu-float-bounds")
  ).toOption.isNone

-- the reasons given for a refusal: a gap too small; inputs above 65504, the largest number
-- of binary16
#guard match verifyReluFloatGapJson (gapJson "\"format\":\"binary16\"," "[0.009]") with
  | .error e => e.startsWith "gap[0]: the propagated gap"
  | .ok _ => false
#guard match verifyReluFloatGapJson ((gapJson "\"format\":\"binary16\"," "[0.01]").replace
    "[-1],\"inputHigh\":[2]" "[66000],\"inputHigh\":[70000]") with
  | .error e => e.startsWith "layers[0], row 0"
  | .ok _ => false

-- the example certificates: a gap proved for a network in binary16 (valid), and a claim below
-- the gap the checker computes (refused)
#eval show IO Unit from do
  let dir := "examples/certificates/"
  let good ← IO.FS.readFile (dir ++ "valid_relu_float_gap_binary16.json")
  let bad ← IO.FS.readFile (dir ++ "invalid_relu_float_gap_binary16_tight.json")
  match verifyReluFloatGapJson good with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"valid example refused: {e}")
  match verifyReluFloatGapJson bad with
  | .ok _ => throw (IO.userError "invalid example accepted")
  | .error e =>
    unless e.startsWith "gap[0]: the propagated gap" do
      throw (IO.userError s!"invalid example refused for another reason: {e}")
