/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNet
public import Englib.Core.NeuralNet.Rounded.Defs

/-!
# Certificates: bounds on the outputs of a ReLU network run in floating point (JSON)

A `relu-float-bounds` certificate is a `relu-bounds` certificate with a floating-point format:

```json
{ "kind": "relu-float-bounds", "format": "binary32",
  "layers": [ { "weights": [[...], ...], "bias": [...] }, ... ],
  "inputLow": [...], "inputHigh": [...], "splits": [4, 4],
  "outputLow": [...], "outputHigh": [...] }
```

It claims that the network **run in floating point** in that format (`binary16`, `binary32`,
`binary64`, `bfloat16`, `e5m2` or `e4m3`, rounding to nearest), with its sums in any order, maps
every input of the box into the claimed box of outputs (`Englib.Core.NeuralNet.Rounded`).

Mixed precision, as accelerators run networks: `"products"` gives the format of the products
(`"exact"` if they are exact, as tensor cores compute the products of `binary16` or `bfloat16`
numbers), `"format"` that of the sums, and `"output"` the format each output is rounded to
(`binary16` when the next layer reads its inputs in it). By default the products are rounded in
`format` and the outputs are not rounded again. Every rounding is to nearest, ties to even.
`"subnormals": "flush"` covers hardware that may flush subnormal results to zero (as Cloud TPUs
do in `bfloat16`): the least positive normal number of each format joins its absolute error
(`Float.Fmt.flush`, `Float.rounds_flush`). The checker propagates intervals
widened by a bound on the rounding error of each row, and checks that no product or partial sum
can overflow.

## Main definitions

* `Cert.VerifiedReluFloat`, `Cert.verifyReluFloatJson`.

## Main statements

* `Cert.VerifiedReluFloat.mem` (in `Englib.Cert.Core.NeuralNetFloat.Meaning`): **every input in
  the box gives, in floating point, outputs within the claimed bounds**.

## Tags

certificate, JSON, neural network, ReLU, floating point, rounding error, IEEE 754
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet
open Englib.Float (Fmt)
open Englib.NeuralNet (Prec)

/-- Raw (untrusted) `relu-float-bounds` certificate: a `relu-bounds` certificate with a
format. -/
structure ReluFloatLit where
  /-- Must be `"relu-float-bounds"`. -/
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
  /-- Claimed lower bounds of the outputs. -/
  outputLow : Array RatLit
  /-- Claimed upper bounds of the outputs. -/
  outputHigh : Array RatLit
  /-- Training inputs: if given, the input box must lie within their range. -/
  training : Option (Array (Array RatLit)) := none
  /-- Name of the network (for the report). -/
  name : Option String := none
  deriving FromJson, ToJson, Repr

/-- The `relu-bounds` fields of a certificate. -/
def ReluFloatLit.toBounds (c : ReluFloatLit) : ReluBoundsLit :=
  { kind := c.kind, layers := c.layers, inputLow := c.inputLow, inputHigh := c.inputHigh,
    splits := c.splits, outputLow := c.outputLow, outputHigh := c.outputHigh,
    training := c.training, name := c.name }

/-- The error model of rounding to nearest in the format named `s` (`Float.Fmt.ofName`), with
the least positive normal number of the format added to its absolute error if `flush`
(`Float.Fmt.flush`): `2^(1 − emax)` for the binary formats, `2^(−6)` for `E4M3`. -/
def fmtOfName (flush : Bool) (s : String) : Option Fmt :=
  if s == "e4m3" then
    some (if flush then Fmt.e4m3.flush Float.Binary.e4m3Grid.minNormal else Fmt.e4m3)
  else (Float.Binary.ofName s).map fun B => if flush then B.fmt.flush B.minNormal else B.fmt

/-- The check: one positive split per input, and on every cell, every row meets its conditions
and the propagated box lies inside the claimed one. -/
def ReluFloatCheck (P : Prec) (net : List Layer) (l u : List Rat) (ks : List Nat)
    (A B : List Rat) : Prop :=
  ks.length = l.length ∧ (∀ k ∈ ks, 0 < k) ∧
    ∀ c ∈ cells l u ks, (boundsF P net c.1 c.2).1 = true ∧
      Within (boundsF P net c.1 c.2).2.1 (boundsF P net c.1 c.2).2.2 A B

instance (P : Prec) (net : List Layer) (l u : List Rat) (ks : List Nat) (A B : List Rat) :
    Decidable (ReluFloatCheck P net l u ks A B) := by
  unfold ReluFloatCheck; infer_instance

/-- A verified `relu-float-bounds` certificate. -/
structure VerifiedReluFloat where
  /-- The names of the formats of the products, the sums and the outputs. -/
  names : String × String × Option String
  /-- Whether subnormal results may be flushed to zero. -/
  flush : Bool
  /-- The precisions. -/
  P : Prec
  /-- The network, the boxes and the splits. -/
  I : ReluInputs
  /-- **Proof** of the check. -/
  ok : ReluFloatCheck P I.net I.l I.u I.ks I.A I.B

/-- Say why a cell fails: the first row whose conditions fail, or the first output bound. -/
def reluFloatWhy (P : Prec) (net : List Layer) (c : List Rat × List Rat) (A B : List Rat) :
    Except String Unit := do
  let cell := s!"the cell from {c.1.map showShort} to {c.2.map showShort}"
  let mut lo := c.1
  let mut hi := c.2
  for L in net, i in [0:net.length] do
    for r in L.W.zip L.b, j in [0:L.W.length] do
      unless rowOk P r.1 r.2 lo hi do
        throw s!"layers[{i}], row {j}: on {cell}, a product, a partial sum or an output may \
          exceed the largest number of its format (or the row is too long for its precision)"
    let lo' := fLo P L lo hi
    let hi' := fHi P L lo hi
    lo := relu lo'
    hi := relu hi'
    if i + 1 = net.length then
      for a in lo', b in hi', alo in A, bhi in B, j in [0:lo'.length] do
        unless decide (alo ≤ a) do
          throw s!"outputLow[{j}]: the propagated bound {showShort a} on {cell}, rounding \
            included, is below the claimed {showShort alo}; a finer split (splits) may \
            tighten it"
        unless decide (b ≤ bhi) do
          throw s!"outputHigh[{j}]: the propagated bound {showShort b} on {cell}, rounding \
            included, is above the claimed {showShort bhi}; a finer split (splits) may \
            tighten it"

/-- Validate a raw `relu-float-bounds` certificate. -/
def verifyReluFloat (c : ReluFloatLit) : Except String VerifiedReluFloat := do
  let cert := c.toBounds
  let fmt := c.format
  unless cert.kind = "relu-float-bounds" do
    throw s!"kind: expected \"relu-float-bounds\", got \"{cert.kind}\""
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
  let I ← reluInputs cert
  if hok : ReluFloatCheck P I.net I.l I.u I.ks I.A I.B then
    pure ⟨(pn, fmt, c.output), flush, P, I, hok⟩
  else
    for c in cells I.l I.u I.ks do reluFloatWhy P I.net c I.A I.B
    throw "internal: bounds"

/-- `verifyReluFloat` of a certificate's JSON value. -/
def verifyReluFloatOfJson (j : Json) : Except String VerifiedReluFloat := do
  let cert ← fromJson? (α := ReluFloatLit) j
  verifyReluFloat cert

/-- Parse a JSON string and `verifyReluFloat` it. -/
def verifyReluFloatJson (s : String) : Except String VerifiedReluFloat := do
  let j ← Json.parse s
  verifyReluFloatOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetFloat

open Englib.Run Englib.Cert

/-- Checks `relu-float-bounds` certificates. -/
def checkReluFloat : KindCheck := .json fun j => do
  let V ← verifyReluFloatOfJson j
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
    s!"  ({run}, sums in any order; {V.I.net.length} layers, \
      {(Englib.NeuralNet.cells V.I.l V.I.u V.I.ks).length} cells, {train}; ",
    [s!"the program {prods}, rounds every sum to nearest in {fmt}{outs} ({sub}, no other \
        intermediate format, no approximate operations), and computes max(0, x) for ReLU",
      "the weights are those of the deployed network (the checker trusts them)",
      "whether the network is an accurate model is a validation question"] ++
    (if V.I.trained then [] else ["inputs like those of the training (give `training`)"]))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "relu-float-bounds", check := checkReluFloat }]

end Englib.Cert.Kinds.CoreNeuralNetFloat
