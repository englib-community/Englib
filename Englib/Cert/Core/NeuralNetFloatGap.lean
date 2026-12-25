/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetFloat
public import Englib.Core.NeuralNet.FloatGap.Defs

/-!
# Certificates: the gap between a ReLU network run in floating point and its exact twin (JSON)

A `relu-float-gap` certificate has the fields of a `relu-float-bounds` certificate (`format`,
`products`, `output`, `subnormals`, `layers`, the input box, `splits`, `training`), with a
claimed gap per output instead of output bounds:

```json
{ "kind": "relu-float-gap", "format": "binary16",
  "layers": [ { "weights": [[...], ...], "bias": [...] }, ... ],
  "inputLow": [...], "inputHigh": [...], "splits": [4, 4],
  "gap": [...] }
```

It claims that for every input `x` of the box, the network **run in floating point** at `x` (any
rounding to nearest the model allows, sums in any order) gives outputs `y'` with
`|y'_k − y_k| ≤ gap[k]`, where `y` is the output of the same network in exact arithmetic at the
same `x` (`Englib.Core.NeuralNet.FloatGap`). The checker propagates, on each cell of the split
box, the exact intervals, the gaps and the box of the values as run (`NeuralNet.gapsT`), and
checks that no product, partial sum or output can overflow.

## Main definitions

* `Cert.VerifiedReluFloatGap`, `Cert.verifyReluFloatGapJson`.

## Main statements

* `Cert.VerifiedReluFloatGap.near` (in `Englib.Cert.Core.NeuralNetFloatGap.Meaning`): **every
  input in the box gives, run in floating point, outputs within the claimed gaps of the exact
  outputs**.

## Tags

certificate, JSON, neural network, ReLU, floating point, rounding error, forward error
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet
open Englib.NeuralNet (Prec)

/-- Raw (untrusted) `relu-float-gap` certificate: the network and precisions of a
`relu-float-bounds` certificate, and a claimed gap per output. -/
structure ReluFloatGapLit where
  /-- Must be `"relu-float-gap"`. -/
  kind : String
  /-- The format of the sums: `"binary16"`, `"binary32"`, `"binary64"`, `"bfloat16"`, `"e5m2"`
  or `"e4m3"`. -/
  format : String
  /-- The format of the products, or `"exact"` (default: `format`). -/
  products : Option String := none
  /-- The format each output of a layer is rounded to (default: none, kept as summed). -/
  output : Option String := none
  /-- `"flush"` if subnormal results may be flushed to zero; `"keep"` (the default) if not. -/
  subnormals : Option String := none
  /-- The layers, input first; ReLU between layers, none after the last. -/
  layers : Array NetLayerLit
  /-- Lower ends of the input box. -/
  inputLow : Array RatLit
  /-- Upper ends of the input box. -/
  inputHigh : Array RatLit
  /-- Number of equal parts along each input (default 1). -/
  splits : Option (Array Nat) := none
  /-- Claimed bound on `|y'_k − y_k|` for each output `k`: float against exact, same input. -/
  gap : Array RatLit
  /-- Training inputs: if given, the input box must lie within their range. -/
  training : Option (Array (Array RatLit)) := none
  /-- Name of the network (for the report). -/
  name : Option String := none
  deriving FromJson, ToJson, Repr

/-- The number of outputs of the layers: the rows of the last layer (the inputs if none). -/
def ReluFloatGapLit.width (c : ReluFloatGapLit) : Nat :=
  match c.layers.back? with
  | some L => L.weights.size
  | none => c.inputLow.size

/-- The `relu-bounds` fields of a certificate, with placeholder output bounds (`0`, one per
output) so that `reluInputs` checks the shapes of the network and of the input box. -/
def ReluFloatGapLit.toBounds (c : ReluFloatGapLit) : ReluBoundsLit :=
  let z : Array RatLit := Array.replicate c.width ⟨0, 1⟩
  { kind := c.kind, layers := c.layers, inputLow := c.inputLow, inputHigh := c.inputHigh,
    splits := c.splits, outputLow := z, outputHigh := z, training := c.training,
    name := c.name }

/-- The check: one positive split per input, and on every cell, every row meets its conditions
on the box of its values as run and the propagated gaps (`gapsT`, both networks reading the same
inputs) are at most the claimed ones `G`. -/
def ReluFloatGapCheck (P : Prec) (net : List Layer) (l u : List Rat) (ks : List Nat)
    (G : List Rat) : Prop :=
  ks.length = l.length ∧ (∀ k ∈ ks, 0 < k) ∧
    ∀ c ∈ cells l u ks, (gapsT P net c.1 c.2 (zeros c.1) c.1 c.2).1 = true ∧
      leAll (gapsT P net c.1 c.2 (zeros c.1) c.1 c.2).2 G = true

instance (P : Prec) (net : List Layer) (l u : List Rat) (ks : List Nat) (G : List Rat) :
    Decidable (ReluFloatGapCheck P net l u ks G) := by
  unfold ReluFloatGapCheck; infer_instance

/-- A verified `relu-float-gap` certificate. -/
structure VerifiedReluFloatGap where
  /-- The names of the formats of the products, the sums and the outputs. -/
  names : String × String × Option String
  /-- Whether subnormal results may be flushed to zero. -/
  flush : Bool
  /-- The precisions. -/
  P : Prec
  /-- The network, the input box and the splits (its output bounds are unused). -/
  I : ReluInputs
  /-- The claimed gaps. -/
  G : List Rat
  /-- **Proof** of the check. -/
  ok : ReluFloatGapCheck P I.net I.l I.u I.ks G

/-- Say why a cell fails: the first row whose conditions fail, or the first gap too small (the
steps of `gapsT`). -/
def reluFloatGapWhy (P : Prec) (net : List Layer) (c : List Rat × List Rat) (G : List Rat) :
    Except String Unit := do
  let cell := s!"the cell from {c.1.map showShort} to {c.2.map showShort}"
  let mut lo := c.1
  let mut hi := c.2
  let mut e := zeros c.1
  let mut fl := c.1
  let mut fh := c.2
  for L in net, i in [0:net.length] do
    let rs := layerT P L lo hi e (clampLo lo hi e fl) (clampHi lo hi e fh)
    for r in rs, j in [0:rs.length] do
      unless r.ok do
        throw s!"layers[{i}], row {j}: on {cell}, a product, a partial sum or an output may \
          exceed the largest number of its format (or the row is too long for its precision)"
    let g := rs.map (·.gap)
    if i + 1 = net.length then
      for a in g, b in G, j in [0:g.length] do
        unless decide (a ≤ b) do
          throw s!"gap[{j}]: the propagated gap {showShort a} on {cell} is above the \
            claimed {showShort b}; a finer split (splits) may tighten it"
    let ah := rs.map (·.ah)
    e := reluGapT ah (rs.map (·.hi)) g
    lo := relu (rs.map (·.al))
    hi := relu ah
    fl := relu (rs.map (·.lo))
    fh := relu (rs.map (·.hi))

/-- Validate a raw `relu-float-gap` certificate. -/
def verifyReluFloatGap (c : ReluFloatGapLit) : Except String VerifiedReluFloatGap := do
  let fmt := c.format
  unless c.kind = "relu-float-gap" do
    throw s!"kind: expected \"relu-float-gap\", got \"{c.kind}\""
  let names := "\"binary16\", \"binary32\", \"binary64\", \"bfloat16\", \"e5m2\" or \"e4m3\""
  let flush ← match c.subnormals with
    | none | some "keep" => pure false
    | some "flush" => pure true
    | some x => throw s!"subnormals: expected \"keep\" or \"flush\", got \"{x}\""
  let some F := fmtOfName flush fmt | throw s!"format: expected {names}, got \"{fmt}\""
  let pn := c.products.getD fmt
  let prod ← if pn == "exact" then pure none else match fmtOfName flush pn with
    | some G => pure (some G)
    | none => throw s!"products: expected \"exact\" or {names}, got \"{pn}\""
  let out ← match c.output with
    | none => pure none
    | some o => match fmtOfName flush o with
      | some G => pure (some G)
      | none => throw s!"output: expected {names}, got \"{o}\""
  let P : Prec := ⟨prod, F, out⟩
  let I ← reluInputs c.toBounds
  checkVector "gap" c.gap I.width
  let G := ratList c.gap
  if hok : ReluFloatGapCheck P I.net I.l I.u I.ks G then
    pure ⟨(pn, fmt, c.output), flush, P, I, G, hok⟩
  else
    for cell in cells I.l I.u I.ks do reluFloatGapWhy P I.net cell G
    throw "internal: gaps"

/-- `verifyReluFloatGap` of a certificate's JSON value. -/
def verifyReluFloatGapOfJson (j : Json) : Except String VerifiedReluFloatGap := do
  let cert ← fromJson? (α := ReluFloatGapLit) j
  verifyReluFloatGap cert

/-- Parse a JSON string and `verifyReluFloatGap` it. -/
def verifyReluFloatGapJson (s : String) : Except String VerifiedReluFloatGap := do
  let j ← Json.parse s
  verifyReluFloatGapOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetFloatGap

open Englib.Run Englib.Cert

/-- Checks `relu-float-gap` certificates. -/
def checkReluFloatGap : KindCheck := .json fun j => do
  let V ← verifyReluFloatGapOfJson j
  let train := if V.I.trained then "inside the range of the training inputs"
    else "training range not given"
  let (pn, fmt, out) := V.names
  let run := if pn == fmt && out.isNone then s!"run in {fmt}"
    else s!"products {if pn == "exact" then "exact" else "in " ++ pn}, sums in {fmt}" ++
      (match out with | some o => s!", outputs rounded to {o}" | none => "")
  let prods := if pn == "exact" then "computes every product exactly"
    else s!"rounds every product to nearest in {pn}"
  let outs := match out with
    | some o => s!", rounds each output of a layer to nearest in {o}"
    | none => ""
  let sub := if V.flush then "may flush subnormal results to zero"
    else "does not flush subnormal numbers to zero"
  pure ("bounded",
    s!"  (float against exact at the same input, {run}, sums in any order; \
      {V.I.net.length} layers, {(Englib.NeuralNet.cells V.I.l V.I.u V.I.ks).length} cells, \
      {train}; ",
    [s!"the program {prods}, rounds every sum to nearest in {fmt}{outs} ({sub}, no other \
        intermediate format, no approximate operations), and computes max(0, x) for ReLU",
      "the inputs are numbers the program reads exactly (rounding them is not covered)",
      "the weights are those of the deployed network (the checker trusts them)",
      "whether the network is an accurate model is a validation question"] ++
    (if V.I.trained then [] else ["inputs like those of the training (give `training`)"]))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "relu-float-gap", check := checkReluFloatGap,
    help := "  kind = relu-float-gap: a ReLU network run in floating point stays within the\n" ++
      "    claimed gaps of its exact twin, at every input of a box\n" }]

end Englib.Cert.Kinds.CoreNeuralNetFloatGap
