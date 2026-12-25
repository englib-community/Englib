/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Float.Defs
import Englib.Cert.Core.NeuralNetFloat

/-!
# Tests: `bfloat16`, and `relu-float-bounds` with subnormal results flushed to zero

`bfloat16` against its use as the upper half of `binary32` (`Float.Binary.bfloat16_decode`):
encodings decoded both ways, and rounding to nearest, ties to even, checked against the values
that rounding the upper 16 bits of a `binary32` encoding gives (computed by hand from the bits:
`0x40490FDB`, `binary32` π, becomes `0x4049`, 3.140625). Then the models the
`relu-float-bounds` checker uses with `"subnormals": "flush"`, a small network run in mixed
precision, and the two example certificates of `examples/python/bfloat16_net.py`.
-/

open Englib Englib.Float Englib.Cert

-- the 16 bits of `bfloat16` are the upper half of a `binary32` encoding: one, the least
-- subnormal number, a negative subnormal number, the largest number, an infinity and a NaN
#guard [0x3F80, 0x0001, 0x8001, 0x7F7F, 0xFF80, 0x7FC0].all fun b =>
  Binary.bfloat16.decode b == Binary.binary32.decode (b * 2 ^ 16)
#guard Binary.bfloat16.decode 0x0001 = some (pow2 (-133))
#guard Binary.bfloat16.decode 0x4049 = some (201 / 64)
-- rounding to nearest, ties to even: `binary32` π becomes 3.140625; `1 + 2^(−8)` is a tie
-- between 1 and `1 + 2^(−7)` and goes to 1 (even); `1 + 3 · 2^(−8)` to `1 + 2^(−6)` (even)
#guard Binary.bfloat16.round (13176795 / 4194304) = some (201 / 64)
#guard Binary.bfloat16.round (1 + pow2 (-8)) = some 1
#guard Binary.bfloat16.round (1 + 3 * pow2 (-8)) = some (1 + pow2 (-6))
-- half the last place above the largest number rounds to `2^128`: an overflow
#guard Binary.bfloat16.round (Binary.bfloat16.maxFinite + pow2 (127 - 8)) = none
#guard Binary.bfloat16.round (Binary.bfloat16.maxFinite + pow2 (127 - 9)) =
  some Binary.bfloat16.maxFinite
-- below the least normal number `2^(−126)`, the spacing is `2^(−133)`
#guard Binary.bfloat16.minNormal = pow2 (-126)
#guard Binary.bfloat16.round (pow2 (-134)) = some 0
#guard Binary.bfloat16.round (3 * pow2 (-135)) = some (pow2 (-133))
-- every `bfloat16` number is a `binary32` number: rounding it to `binary32` keeps it
#guard [0x3F80, 0x0001, 0x8001, 0x7F7F, 0x4049, 0x1234].all fun b =>
  match Binary.bfloat16.decode b with
  | some x => Binary.binary32.roundRaw x == x
  | none => false
-- the product of two `bfloat16` numbers with 8 significant bits each is exact in `binary32`
#guard Binary.binary32.roundRaw ((255 / 128) * (255 / 128)) = (255 / 128) * (255 / 128)
#guard Binary.bfloat16.roundRaw ((255 / 128) * (255 / 128)) ≠ (255 / 128) * (255 / 128)

-- the error models: `u = 2^(−8)`, `eta = 2^(−134)`; with flushing, the least normal number of
-- each format joins `eta`
#guard (Fmt.ofName "bfloat16").map (fun F => (F.u, F.eta)) = some (pow2 (-8), pow2 (-134))
#guard (fmtOfName false "bfloat16").map (·.eta) = some (pow2 (-134))
#guard (fmtOfName true "bfloat16").map (·.eta) = some (pow2 (-134) + pow2 (-126))
#guard (fmtOfName true "binary16").map (·.eta) = some (pow2 (-25) + pow2 (-14))
#guard (fmtOfName true "e4m3").map (fun F => (F.eta, F.max)) = some (1 / 1024 + 1 / 64, 448)
#guard (fmtOfName false "e4m3").map (·.eta) = some (1 / 1024)
#guard (fmtOfName true "binary8").isNone

/-- `max(0, x) − max(0, x − 1)`, the input clipped to [0, 1]. -/
def bfClip : List NeuralNet.Layer := [⟨[[1], [1]], [0, -1]⟩, ⟨[[1, -1]], [0]⟩]

/-- Products exact, sums in `binary32`, outputs in `bfloat16`, subnormal results flushed to
zero or not. -/
def bfMixed (flush : Bool) : NeuralNet.Prec :=
  ⟨none, (fmtOfName flush "binary32").getD default, fmtOfName flush "bfloat16"⟩

/- On [−1, 2] the exact propagation gives [−1, 2]; the rounding of the outputs to `bfloat16`
(relative error `2^(−8)`) widens it past [−1.001, 2.001], not past [−1.02, 2.02]. Flushing
subnormal results adds `2^(−126)` per rounding, far below the claims' margin. Run in `bfloat16`
throughout, sums included, [−1.02, 2.02] is refused and [−1.1, 2.1] holds. -/
#guard !decide (ReluFloatCheck (bfMixed false) bfClip [-1] [2] [3]
  [-1001 / 1000] [2001 / 1000])
#guard decide (ReluFloatCheck (bfMixed false) bfClip [-1] [2] [3] [-102 / 100] [202 / 100])
#guard decide (ReluFloatCheck (bfMixed true) bfClip [-1] [2] [3] [-102 / 100] [202 / 100])
#guard !decide (ReluFloatCheck (.uniform ((fmtOfName true "bfloat16").getD default)) bfClip
  [-1] [2] [3] [-102 / 100] [202 / 100])
#guard decide (ReluFloatCheck (.uniform ((fmtOfName true "bfloat16").getD default)) bfClip
  [-1] [2] [3] [-11 / 10] [21 / 10])

-- the JSON field `subnormals`: `"keep"` and `"flush"`, anything else refused
/-- A certificate for `bfClip` with the given `subnormals` field. -/
def bfJson (sub : String) : String :=
  "{\"kind\":\"relu-float-bounds\",\"format\":\"binary32\",\"products\":\"exact\"," ++
  "\"output\":\"bfloat16\"," ++ sub ++ "\"layers\":[{\"weights\":[[1],[1]],\"bias\":[0,-1]}," ++
  "{\"weights\":[[1,-1]],\"bias\":[0]}],\"inputLow\":[-1],\"inputHigh\":[2],\"splits\":[3]," ++
  "\"outputLow\":[-1.02],\"outputHigh\":[2.02]}"
#guard (verifyReluFloatJson (bfJson "")).toOption.isSome
#guard (verifyReluFloatJson (bfJson "\"subnormals\":\"keep\",")).toOption.isSome
#guard ((verifyReluFloatJson (bfJson "\"subnormals\":\"flush\",")).toOption.map
  (·.flush)) = some true
#guard (verifyReluFloatJson (bfJson "\"subnormals\":\"daz\",")).toOption.isNone

-- the example certificates: products exact, sums in `binary32`, outputs in `bfloat16`,
-- subnormal results flushed (valid); the same bounds claimed with sums in `bfloat16` (refused)
#eval show IO Unit from do
  let dir := "examples/certificates/"
  let good ← IO.FS.readFile (dir ++ "valid_relu_float_bounds_bfloat16_mixed.json")
  let bad ← IO.FS.readFile (dir ++ "invalid_relu_float_bounds_bfloat16_sums_tight.json")
  match verifyReluFloatJson good with
  | .ok V => unless V.flush do throw (IO.userError "valid example: expected flush")
  | .error e => throw (IO.userError s!"valid example refused: {e}")
  if (verifyReluFloatJson bad).toOption.isSome then
    throw (IO.userError "invalid example accepted")
