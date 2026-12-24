/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNet
public import Englib.Core.NeuralNet.Quantized.Defs

/-!
# Certificates: bounds on the outputs of a quantised network run in integer arithmetic (JSON)

A `quantized-net-bounds` certificate claims that a quantised network, run in integer arithmetic
as `Englib.Core.NeuralNet.Quantized` describes it, maps every input of a box into a box of
outputs, and that no accumulator overflows:

```json
{ "kind": "quantized-net-bounds", "rounding": "tiesAway", "accumulatorBits": 32,
  "layers": [ { "weights": [[...], ...], "bias": [...], "inputZero": -3,
                "multiplier": ["1234/1048576", ...], "outputZero": -128,
                "outputMin": -128, "outputMax": 127 }, ... ],
  "inputLow": [...], "inputHigh": [...], "splits": [4, 4],
  "outputLow": [...], "outputHigh": [...] }
```

Output `i` of a layer is `clamp(outputMin, outputMax, outputZero + R(multiplier_i · (bias_i +
Σ_j weights_ij (x_j − inputZero))))`, `R` the rounding named by `rounding`. The weights, biases,
zero points and clamps must be integers, the multipliers fractions at least 0 (a fixed-point
multiplier `M₀ · 2^(−shift)` exactly). Every partial sum of an accumulator must stay within
`2^(accumulatorBits − 1) − 1` in magnitude, in any order. The checker propagates exact bounds
through the network, on each cell of an optional split of the input box.

## Main definitions

* `Cert.QuantNetLit`, `Cert.VerifiedQuantNet`, `Cert.verifyQuantNetJson`.

## Main statements

* `Cert.VerifiedQuantNet.mem` and `Cert.VerifiedQuantNet.acc` (in
  `Englib.Cert.Core.NeuralNetQuantized.Meaning`): **every input in the box gives outputs within
  the claimed bounds**, and no accumulator leaves its range.

## Tags

certificate, JSON, neural network, quantisation, int8, integer arithmetic
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet

/-- The bits of the accumulator when the certificate does not say: 32, the `int32` accumulators
of 8-bit integer inference. -/
def defaultAccBits : Nat := 32

/-- One quantised layer in JSON. -/
structure QuantLayerLit where
  /-- Weights (integers), one row per output. -/
  weights : Array (Array RatLit)
  /-- Biases (integers, in the accumulator's scale), one per output. -/
  bias : Array RatLit
  /-- The zero point of the input (an integer). -/
  inputZero : RatLit
  /-- The multiplier of each row (a fraction at least 0). -/
  multiplier : Array RatLit
  /-- The zero point of the output (an integer). -/
  outputZero : RatLit
  /-- The least output (an integer): the clamp. -/
  outputMin : RatLit
  /-- The greatest output (an integer): the clamp. -/
  outputMax : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `quantized-net-bounds` certificate. -/
structure QuantNetLit where
  /-- Must be `"quantized-net-bounds"`. -/
  kind : String
  /-- The rounding of the requantisation: `"tiesToEven"`, `"tiesUp"`, `"tiesAway"`, `"floor"`,
  `"ceil"` or `"towardZero"`. -/
  rounding : String
  /-- The bits of the accumulator, sign included (default 32). -/
  accumulatorBits : Option Nat := none
  /-- The layers, input first. -/
  layers : Array QuantLayerLit
  /-- Lower ends of the input box. -/
  inputLow : Array RatLit
  /-- Upper ends of the input box. -/
  inputHigh : Array RatLit
  /-- Number of equal parts along each input (default 1). -/
  splits : Option (Array Nat) := none
  /-- Claimed lower bounds of the outputs. -/
  outputLow : Array RatLit
  /-- Claimed upper bounds of the outputs. -/
  outputHigh : Array RatLit
  /-- Name of the network (for the report). -/
  name : Option String := none
  deriving FromJson, ToJson, Repr

/-- The check: one positive split per input, and on every cell, every row meets its conditions
and the propagated box lies inside the claimed one. -/
def QuantNetCheck (R : QRound) (acc : Rat) (net : List QLayer) (l u : List Rat) (ks : List Nat)
    (A B : List Rat) : Prop :=
  ks.length = l.length ∧ (∀ k ∈ ks, 0 < k) ∧
    ∀ c ∈ cells l u ks, (qBounds R acc net c.1 c.2).1 = true ∧
      Within (qBounds R acc net c.1 c.2).2.1 (qBounds R acc net c.1 c.2).2.2 A B

instance (R : QRound) (acc : Rat) (net : List QLayer) (l u : List Rat) (ks : List Nat)
    (A B : List Rat) : Decidable (QuantNetCheck R acc net l u ks A B) := by
  unfold QuantNetCheck; infer_instance

/-- A verified `quantized-net-bounds` certificate. -/
structure VerifiedQuantNet where
  /-- The rounding and its name. -/
  R : QRound
  /-- Its name. -/
  rounding : String
  /-- The bits of the accumulator. -/
  bits : Nat
  /-- The network. -/
  net : List QLayer
  /-- Input box, lower ends. -/
  l : List Rat
  /-- Input box, upper ends. -/
  u : List Rat
  /-- Splits. -/
  ks : List Nat
  /-- Claimed output bounds, lower. -/
  A : List Rat
  /-- Claimed output bounds, upper. -/
  B : List Rat
  /-- **Proof** of the check, the accumulator bounded by `2^(bits − 1) − 1`. -/
  ok : QuantNetCheck R (2 ^ (bits - 1) - 1) net l u ks A B

/-- Whether a fraction is an integer. -/
def isInt (q : Rat) : Bool := q.den == 1

/-- Say why a cell fails: the first row whose conditions fail, or the first output bound. -/
def quantWhy (R : QRound) (acc : Rat) (net : List QLayer) (c : List Rat × List Rat)
    (A B : List Rat) : Except String Unit := do
  let cell := s!"the cell from {c.1.map showShort} to {c.2.map showShort}"
  let mut lo := c.1
  let mut hi := c.2
  for L in net, i in [0:net.length] do
    for r in (L.W.zip L.b).zip L.m, j in [0:L.W.length] do
      unless qRowOk acc L r.1.1 r.1.2 r.2 lo hi do
        throw s!"layers[{i}], row {j}: on {cell}, a partial sum of the accumulator may reach \
          {showShort (accAbs L.zx r.1.1 r.1.2 lo hi)} in magnitude, more than {showShort acc}"
    let lo' := qLayerLo R L lo hi
    let hi' := qLayerHi R L lo hi
    lo := lo'
    hi := hi'
    if i + 1 = net.length then
      for a in lo', b in hi', alo in A, bhi in B, j in [0:lo'.length] do
        unless decide (alo ≤ a) do
          throw s!"outputLow[{j}]: the propagated bound {showShort a} on {cell} is below the \
            claimed {showShort alo}; a finer split (splits) may tighten it"
        unless decide (b ≤ bhi) do
          throw s!"outputHigh[{j}]: the propagated bound {showShort b} on {cell} is above the \
            claimed {showShort bhi}; a finer split (splits) may tighten it"

/-- Validate a raw `quantized-net-bounds` certificate. -/
def verifyQuantNet (c : QuantNetLit) : Except String VerifiedQuantNet := do
  unless c.kind = "quantized-net-bounds" do
    throw s!"kind: expected \"quantized-net-bounds\", got \"{c.kind}\""
  let some R := QRound.ofName c.rounding
    | throw s!"rounding: expected \"tiesToEven\", \"tiesUp\", \"tiesAway\", \"floor\", \"ceil\" \
        or \"towardZero\", got \"{c.rounding}\""
  let bits := c.accumulatorBits.getD defaultAccBits
  unless 2 ≤ bits do throw "accumulatorBits: at least 2"
  -- the shapes, through the reader of `relu-bounds`
  let layers : Array NetLayerLit := c.layers.map fun L => ⟨L.weights, L.bias⟩
  let shape : ReluBoundsLit :=
    ⟨"relu-bounds", layers, c.inputLow, c.inputHigh, c.splits, c.outputLow, c.outputHigh,
      none, none⟩
  let I ← reluInputs shape
  let mut net : List QLayer := []
  for L in c.layers, i in [0:c.layers.size] do
    checkVector s!"layers[{i}].multiplier" L.multiplier L.weights.size
    let W := L.weights.toList.map ratList
    let b := ratList L.bias
    unless W.all (·.all isInt) do throw s!"layers[{i}].weights: integers expected"
    unless b.all isInt do throw s!"layers[{i}].bias: integers expected"
    for (f, v) in [("inputZero", L.inputZero), ("outputZero", L.outputZero),
        ("outputMin", L.outputMin), ("outputMax", L.outputMax)] do
      unless isInt v.toRat do throw s!"layers[{i}].{f}: an integer expected"
    let m := ratList L.multiplier
    for v in m, j in [0:m.length] do
      unless decide (0 ≤ v) do throw s!"layers[{i}].multiplier[{j}]: must be at least 0"
    unless decide (L.outputMin.toRat ≤ L.outputMax.toRat) do
      throw s!"layers[{i}].outputMax: below outputMin"
    net := net ++ [⟨W, b, L.inputZero.toRat, m, L.outputZero.toRat, L.outputMin.toRat,
      L.outputMax.toRat⟩]
  let acc : Rat := 2 ^ (bits - 1) - 1
  if hok : QuantNetCheck R acc net I.l I.u I.ks I.A I.B then
    pure ⟨R, c.rounding, bits, net, I.l, I.u, I.ks, I.A, I.B, hok⟩
  else
    for cell in cells I.l I.u I.ks do quantWhy R acc net cell I.A I.B
    throw "internal: bounds"

/-- `verifyQuantNet` of a certificate's JSON value. -/
def verifyQuantNetOfJson (j : Json) : Except String VerifiedQuantNet := do
  let cert ← fromJson? (α := QuantNetLit) j
  verifyQuantNet cert

/-- Parse a JSON string and `verifyQuantNet` it. -/
def verifyQuantNetJson (s : String) : Except String VerifiedQuantNet := do
  let j ← Json.parse s
  verifyQuantNetOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetQuantized

open Englib.Run Englib.Cert

/-- Checks `quantized-net-bounds` certificates. -/
def checkQuantNet : KindCheck := .json fun j => do
  let V ← verifyQuantNetOfJson j
  pure ("bounded",
    s!"  (integer arithmetic, requantisation rounded {V.rounding}, {V.bits}-bit \
      accumulators; {V.net.length} layers, \
      {(Englib.NeuralNet.cells V.l V.u V.ks).length} cells; ",
    [s!"the runtime computes each output as clamp(outputMin, outputMax, outputZero + \
        R(multiplier · (bias + Σ weights · (x − inputZero)))) with R rounding {V.rounding}, \
        in {V.bits}-bit accumulators",
      "the integers are those of the deployed network (the checker trusts them)",
      "whether the quantised network is an accurate model is a validation question"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "quantized-net-bounds", check := checkQuantNet }]

end Englib.Cert.Kinds.CoreNeuralNetQuantized
