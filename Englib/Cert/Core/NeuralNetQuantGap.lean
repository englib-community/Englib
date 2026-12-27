/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetQuantGapGraph
public import Englib.Cert.Core.NeuralNetQuantized
public import Englib.Core.NeuralNet.QuantGap.Defs

/-!
# Certificates: the gap between a quantised network and its reference network (JSON)

A `quantized-net-gap` certificate has the quantised network of a `quantized-net-bounds`
certificate (`rounding`, `accumulatorBits`, `layers`), the quantisation of its input, the scale
of the output of each layer, a reference network with rational weights (the layers of a
`relu-bounds` certificate: ReLU between them, none after the last), the input box and a claimed
gap per output:

```json
{ "kind": "quantized-net-gap", "rounding": "tiesToEven", "accumulatorBits": 32,
  "inputScale": "1/127", "inputZero": 0, "inputMin": -128, "inputMax": 127,
  "layers": [ { "weights": [[...], ...], "bias": [...], "inputZero": 0,
                "multiplier": [...], "outputZero": -128,
                "outputMin": -128, "outputMax": 127 }, ... ],
  "outputScales": ["3/1000", ...],
  "reference": [ { "weights": [[...], ...], "bias": [...] }, ... ],
  "inputLow": [-1, -1], "inputHigh": [1, 1], "splits": [4, 4],
  "gap": [...] }
```

It claims that for every input `x` of the box, the quantised input
`q = clamp(inputMin, inputMax, inputZero + R(x / inputScale))` (`R` the certificate's rounding),
run through the quantised network, gives outputs `q_y` with
`|s_out (q_y − z_out) − y_k| ≤ gap[k]`, where `s_out` is the last of `outputScales`, `z_out`
the `outputZero` of the last layer and `y` the output of the reference network at `x`
(`Englib.Core.NeuralNet.QuantGap`). The hidden layers must clamp from their zero point (a fused
ReLU), and each layer's `inputZero` must be the `outputZero` of the layer before (`inputZero`
for the first). The checker also refuses an accumulator that may leave
`2^(accumulatorBits − 1) − 1` in magnitude for any input in the range of its layer's input.

A certificate with `nodes` in place of `layers` is about an integer network graph, with
convolutions: `Englib.Cert.Core.NeuralNetQuantGapGraph`.

## Main definitions

* `Cert.QuantGapLit`, `Cert.VerifiedQuantGap`, `Cert.verifyQuantGapJson`.
* `Cert.VerifiedNetGap`, `Cert.verifyNetGapOfJson`: a certificate of either form.

## Main statements

* `Cert.VerifiedQuantGap.near` (in `Englib.Cert.Core.NeuralNetQuantGap.Meaning`): **every input
  in the box gives, through the quantised network, dequantised outputs within the claimed gaps
  of the reference outputs**.

## Tags

certificate, JSON, neural network, quantisation, int8, reference network, forward error
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet

/-- Raw (untrusted) `quantized-net-gap` certificate. -/
structure QuantGapLit where
  /-- Must be `"quantized-net-gap"`. -/
  kind : String
  /-- The rounding of the requantisation and of the input: `"tiesToEven"`, `"tiesUp"`,
  `"tiesAway"`, `"floor"`, `"ceil"` or `"towardZero"`. -/
  rounding : String
  /-- The bits of the accumulator, sign included (default 32). -/
  accumulatorBits : Option Nat := none
  /-- The scale of the input (greater than 0). -/
  inputScale : RatLit
  /-- The zero point of the input, an integer (default: the `inputZero` of the first layer). -/
  inputZero : Option RatLit := none
  /-- The least quantised input (an integer). -/
  inputMin : RatLit
  /-- The greatest quantised input (an integer). -/
  inputMax : RatLit
  /-- The quantised layers, input first, as in `quantized-net-bounds`. -/
  layers : Array QuantLayerLit
  /-- The scale of the output of each layer (greater than 0); the last is that of the
  network's output. -/
  outputScales : Array RatLit
  /-- The reference network: its layers, with ReLU between them and none after the last. -/
  reference : Array NetLayerLit
  /-- Lower ends of the input box. -/
  inputLow : Array RatLit
  /-- Upper ends of the input box. -/
  inputHigh : Array RatLit
  /-- Number of equal parts along each input (default 1). -/
  splits : Option (Array Nat) := none
  /-- Claimed bound on `|s_out (q_y − z_out) − y_k|` for each output `k`. -/
  gap : Array RatLit
  /-- Name of the network (for the report). -/
  name : Option String := none
  deriving FromJson, ToJson, Repr

/-- The check: one positive split per input, the input quantisation well formed, no
accumulator out of range, and on every cell every layer meeting its conditions and the
propagated gaps at most the claimed ones `G`. -/
def QuantGapCheck (R : QRound) (acc : Rat) (I : QInput) (net : List QGLayer) (l u : List Rat)
    (ks : List Nat) (G : List Rat) : Prop :=
  ks.length = l.length ∧ (∀ k ∈ ks, 0 < k) ∧ qInputOk I = true ∧
    accOk acc I.lo I.hi (net.map (·.Q)) = true ∧
    ∀ c ∈ cells l u ks, qgCellOk R I net c.1 c.2 G = true

instance (R : QRound) (acc : Rat) (I : QInput) (net : List QGLayer) (l u : List Rat)
    (ks : List Nat) (G : List Rat) : Decidable (QuantGapCheck R acc I net l u ks G) := by
  unfold QuantGapCheck; infer_instance

/-- A verified `quantized-net-gap` certificate. -/
structure VerifiedQuantGap where
  /-- The rounding. -/
  R : QRound
  /-- Its name. -/
  rounding : String
  /-- The bits of the accumulator. -/
  bits : Nat
  /-- The quantisation of the input. -/
  I : QInput
  /-- The quantised layers with their output scales and reference layers. -/
  net : List QGLayer
  /-- Input box, lower ends. -/
  l : List Rat
  /-- Input box, upper ends. -/
  u : List Rat
  /-- Splits. -/
  ks : List Nat
  /-- The claimed gaps. -/
  G : List Rat
  /-- **Proof** of the check, the accumulator bounded by `2^(bits − 1) − 1`. -/
  ok : QuantGapCheck R (2 ^ (bits - 1) - 1) I net l u ks G

/-- Say why a cell fails: the first layer whose conditions fail, or the first gap too small. -/
def quantGapWhy (R : QRound) (I : QInput) (net : List QGLayer) (c : List Rat × List Rat)
    (G : List Rat) : Except String Unit := do
  let cell := s!"the cell from {c.1.map showShort} to {c.2.map showShort}"
  let mut lo := c.1
  let mut hi := c.2
  let mut e := inGap R I c.1 c.2
  let mut sx := I.s
  let mut zp := I.z
  for L in net, i in [0:net.length] do
    let last := i + 1 = net.length
    unless qgLayerOk sx zp L last do
      throw s!"layers[{i}]: the layer does not match its reference or its neighbours (scales, \
        zero points, shapes, clamp)"
    let g := if last then
      rowsGap (fun wq bq m wr br => lastRowGap R sx L wq bq m wr br lo hi e)
        L.Q.W L.Q.b L.Q.m L.ref.W L.ref.b
    else
      rowsGap (fun wq bq m wr br => hidRowGap R sx L wq bq m wr br lo hi e)
        L.Q.W L.Q.b L.Q.m L.ref.W L.ref.b
    if last then
      for a in g, b in G, j in [0:g.length] do
        unless decide (a ≤ b) do
          throw s!"gap[{j}]: the propagated gap {showShort a} on {cell} is above the \
            claimed {showShort b}; a finer split (splits) may tighten it"
    e := g
    let lo' := relu (affLo L.ref lo hi)
    hi := relu (affHi L.ref lo hi)
    lo := lo'
    sx := L.sy
    zp := L.Q.zy

/-- Validate a raw `quantized-net-gap` certificate. -/
def verifyQuantGap (c : QuantGapLit) : Except String VerifiedQuantGap := do
  unless c.kind = "quantized-net-gap" do
    throw s!"kind: expected \"quantized-net-gap\", got \"{c.kind}\""
  let some R := QRound.ofName c.rounding
    | throw s!"rounding: expected \"tiesToEven\", \"tiesUp\", \"tiesAway\", \"floor\", \"ceil\" \
        or \"towardZero\", got \"{c.rounding}\""
  let bits := c.accumulatorBits.getD defaultAccBits
  unless 2 ≤ bits do throw "accumulatorBits: at least 2"
  -- the shapes of the quantised network, through the reader of `relu-bounds`
  let layers : Array NetLayerLit := c.layers.map fun L => ⟨L.weights, L.bias⟩
  let width := match c.layers.back? with
    | some L => L.weights.size
    | none => c.inputLow.size
  let z : Array RatLit := Array.replicate width ⟨0, 1⟩
  let shape : ReluBoundsLit :=
    ⟨"relu-bounds", layers, c.inputLow, c.inputHigh, c.splits, z, z, none, none⟩
  let S ← reluInputs shape
  checkVector "gap" c.gap S.width
  checkVector "outputScales" c.outputScales c.layers.size
  unless c.reference.size = c.layers.size do
    throw s!"reference: {c.reference.size} layers for {c.layers.size} quantised layers"
  for (f, v) in [("inputScale", c.inputScale), ("inputMin", c.inputMin),
      ("inputMax", c.inputMax)] do
    checkVector f #[v] 1
  let s := c.inputScale.toRat
  unless decide (0 < s) do throw "inputScale: must be greater than 0"
  unless isInt c.inputMin.toRat && isInt c.inputMax.toRat do
    throw "inputMin, inputMax: integers expected"
  unless decide (c.inputMin.toRat ≤ c.inputMax.toRat) do throw "inputMax: below inputMin"
  let zin ← match c.inputZero, c.layers[0]? with
    | some v, _ => do checkVector "inputZero" #[v] 1; pure v.toRat
    | none, some L => pure L.inputZero.toRat
    | none, none => throw "layers: at least one layer"
  unless isInt zin do throw "inputZero: an integer expected"
  let I : QInput := ⟨s, zin, c.inputMin.toRat, c.inputMax.toRat⟩
  let mut net : List QGLayer := []
  let mut zp := zin
  for L in c.layers, Rf in c.reference, sy in c.outputScales, i in [0:c.layers.size] do
    checkVector s!"layers[{i}].multiplier" L.multiplier L.weights.size
    let W := L.weights.toList.map ratList
    let b := ratList L.bias
    unless W.all (·.all isInt) do throw s!"layers[{i}].weights: integers expected"
    unless b.all isInt do throw s!"layers[{i}].bias: integers expected"
    for (f, v) in [("inputZero", L.inputZero), ("outputZero", L.outputZero),
        ("outputMin", L.outputMin), ("outputMax", L.outputMax)] do
      checkVector s!"layers[{i}].{f}" #[v] 1
      unless isInt v.toRat do throw s!"layers[{i}].{f}: an integer expected"
    let m := ratList L.multiplier
    for v in m, j in [0:m.length] do
      unless decide (0 ≤ v) do throw s!"layers[{i}].multiplier[{j}]: must be at least 0"
    unless decide (L.outputMin.toRat ≤ L.outputMax.toRat) do
      throw s!"layers[{i}].outputMax: below outputMin"
    unless L.inputZero.toRat == zp do
      throw s!"layers[{i}].inputZero: {showShort L.inputZero.toRat}, but the input it reads \
        has the zero point {showShort zp}"
    if i + 1 < c.layers.size then
      unless L.outputMin.toRat == L.outputZero.toRat do
        throw s!"layers[{i}].outputMin: a hidden layer must clamp from its outputZero (a fused \
          ReLU, as the ReLU of the reference)"
    unless decide (0 < sy.toRat) do throw s!"outputScales[{i}]: must be greater than 0"
    -- the reference layer has the shape of the quantised one
    unless Rf.weights.size = L.weights.size do
      throw s!"reference[{i}].weights: {Rf.weights.size} rows for {L.weights.size} in \
        layers[{i}]"
    for row in Rf.weights, rq in L.weights, r in [0:Rf.weights.size] do
      checkVector s!"reference[{i}].weights[{r}]" row rq.size
    checkVector s!"reference[{i}].bias" Rf.bias L.weights.size
    let Q : QLayer := ⟨W, b, L.inputZero.toRat, m, L.outputZero.toRat, L.outputMin.toRat,
      L.outputMax.toRat⟩
    net := net ++ [⟨Q, sy.toRat, ⟨Rf.weights.toList.map ratList, ratList Rf.bias⟩⟩]
    zp := L.outputZero.toRat
  let G := ratList c.gap
  let acc : Rat := 2 ^ (bits - 1) - 1
  if hok : QuantGapCheck R acc I net S.l S.u S.ks G then
    pure ⟨R, c.rounding, bits, I, net, S.l, S.u, S.ks, G, hok⟩
  else
    unless accOk acc I.lo I.hi (net.map (·.Q)) do
      throw s!"layers: an accumulator may exceed {showShort acc} in magnitude, for inputs in \
        the range of its layer's input ({bits}-bit accumulators)"
    for cell in cells S.l S.u S.ks do quantGapWhy R I net cell G
    throw "internal: gaps"

/-- `verifyQuantGap` of a certificate's JSON value. -/
def verifyQuantGapOfJson (j : Json) : Except String VerifiedQuantGap := do
  let cert ← fromJson? (α := QuantGapLit) j
  verifyQuantGap cert

/-- A verified `quantized-net-gap` certificate, of either form. -/
inductive VerifiedNetGap where
  /-- Plain layers. -/
  | layers (V : VerifiedQuantGap)
  /-- An integer network graph. -/
  | graph (V : VerifiedQuantGapGraph)

/-- The fields of a certificate of plain layers that one with `nodes` must not have. -/
def quantGapLayerFields : List String :=
  ["rounding", "accumulatorBits", "layers", "outputScales", "splits"]

/-- Validate the JSON value of a `quantized-net-gap` certificate: with `nodes`, an integer network
graph (`verifyQuantGapGraph`); else plain layers (`verifyQuantGap`). -/
def verifyNetGapOfJson (j : Json) : Except String VerifiedNetGap := do
  match (j.getObjVal? "nodes").toOption with
  | none => return .layers (← verifyQuantGapOfJson j)
  | some ns =>
    for f in quantGapLayerFields do
      if (j.getObjVal? f).toOption.isSome then
        throw s!"{f}: a certificate with nodes has no field \"{f}\""
    checkIntOpFields (← ns.getArr?)
    return .graph (← verifyQuantGapGraph (← fromJson? (α := QuantGapGraphLit) j))

/-- Parse a JSON string and `verifyQuantGap` it. -/
def verifyQuantGapJson (s : String) : Except String VerifiedQuantGap := do
  let j ← Json.parse s
  verifyQuantGapOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetQuantGap

open Englib.Run Englib.Cert

/-- What is said of a verified certificate of an integer network graph. -/
def sayGraph (V : VerifiedQuantGapGraph) : Verdict × String × List String :=
  let laws := intLawNames V.Q.ops
  let sm := V.samples.length
  let agree := if sm = 0 then "" else s!"; {sm} recorded outputs reproduced"
  ("bounded",
    s!"  (integer network against its original at the same real input, with the quantisation of \
      the input, the requantisations and the saturations; {V.Q.ops.size} operations in integers, \
      {V.Q.ref.size} in the original, {graphLeaves V.t} leaves{agree}; ",
    ["the runtime quantises each input to clamp(inputMin, inputMax, m), with m an integer within \
        inputError of inputZero + x / inputScale"] ++
    (if laws.isEmpty then [] else
      [s!"the runtime requantises as {String.intercalate ", " laws} (its reference code)"]) ++
    ["the integers are those of the deployed network and the reference is the network that it \
        approximates, with its value over the real numbers",
      "whether the reference network is an accurate model is a validation question"])

/-- What is said of a verified certificate of plain layers. -/
def sayLayers (V : VerifiedQuantGap) : Verdict × String × List String :=
  ("bounded",
    s!"  (quantised network against its reference at the same input, requantisation and \
      input rounded {V.rounding}, {V.bits}-bit accumulators; {V.net.length} layers, \
      {(Englib.NeuralNet.cells V.l V.u V.ks).length} cells; ",
    [s!"the runtime quantises each input as clamp(inputMin, inputMax, inputZero + \
        R(x / inputScale)) and computes each output as clamp(outputMin, outputMax, outputZero \
        + R(multiplier · (bias + Σ weights · (x − inputZero)))), R rounding {V.rounding}",
      "the integers are those of the deployed network and the reference weights those of the \
        network it approximates (the checker trusts them)",
      "whether the reference network is an accurate model is a validation question"])

/-- Checks `quantized-net-gap` certificates. -/
def checkQuantGap : KindCheck := .json fun j => do
  match ← verifyNetGapOfJson j with
  | .layers V => pure (sayLayers V)
  | .graph V => pure (sayGraph V)

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "quantized-net-gap", check := checkQuantGap,
    help := "  kind = quantized-net-gap: a quantised network, dequantised, stays within the\n" ++
      "    claimed gaps of its reference network, at every input of a box (plain layers, or\n" ++
      "    a graph with convolutions, residual additions and pooling)\n" }]

end Englib.Cert.Kinds.CoreNeuralNetQuantGap
