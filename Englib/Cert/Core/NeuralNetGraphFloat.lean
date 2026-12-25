/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetGraph
public import Englib.Cert.Core.NeuralNetFloat
public import Englib.Core.NeuralNet.GraphFloat.Defs

/-!
# Certificates: bounds on the outputs of a network graph run in floating point (JSON)

A `net-graph-float-bounds` certificate is a `net-graph-bounds` certificate with the precisions
of `relu-float-bounds`:

```json
{ "kind": "net-graph-float-bounds", "format": "binary16",
  "nodes": [ { "op": "conv2d", ... }, { "op": "relu" }, { "op": "add", "inputs": [0, 2] },
             { "op": "dense", ... } ],
  "inputLow": [...], "inputHigh": [...], "splits": [...],
  "outputLow": [...], "outputHigh": [...] }
```

It claims that the network graph **run in floating point** maps every input of the box into the
claimed box of outputs, for every rounding the model allows and every order of the sums
(`Englib.Core.NeuralNet.GraphFloat`). The nodes are those of `net-graph-bounds` (read by
`Cert.readOp`), and the precisions those of `relu-float-bounds`: `"format"` for the sums,
`"products"` (a format or `"exact"`), `"output"` (the format each output of an affine map, a
sum or the product of a leaky ReLU is rounded to, after `format`) and `"subnormals"` (`"keep"`
or `"flush"`).

Each operation is modelled as run: an affine row (`dense`, `sparse`, `conv2d`, `scale`) as a
row of `relu-float-bounds`, its terms summed in any order; `add`, each entry rounded in
`format`, then in `output`; `relu`, `maxpool2d`, `maxpool` and `globalMaxPool` exact; a leaky
ReLU's product `slope · x` rounded as an entry of an `add`, unless the slope is 0 or 1.
**`sigmoid`, `tanh` and `softmax` are refused**: their value in floating point depends on a
library's exponential, whose accuracy is not proved. The checker propagates boxes widened by
the rounding error of each operation, on each cell of an optional split of the input box, and
checks that no rounded result can overflow.

## Main definitions

* `Cert.GraphFloatLit`, `Cert.VerifiedGraphFloat`, `Cert.verifyGraphFloatJson`.

## Main statements

* `Cert.VerifiedGraphFloat.mem` (in `Englib.Cert.Core.NeuralNetGraphFloat.Meaning`): **every
  input in the box gives, in floating point, outputs within the claimed bounds**.

## Tags

certificate, JSON, neural network, convolution, residual network, floating point, rounding error
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet
open Englib.Float (Fmt)

/-- Raw (untrusted) `net-graph-float-bounds` certificate: a `net-graph-bounds` certificate with
the precisions of `relu-float-bounds`. -/
structure GraphFloatLit where
  /-- Must be `"net-graph-float-bounds"`. -/
  kind : String
  /-- The format of the sums: `"binary16"`, `"binary32"`, `"binary64"`, `"bfloat16"`, `"e5m2"`
  or `"e4m3"`. -/
  format : String
  /-- The format of the products, or `"exact"` (default: `format`). -/
  products : Option String := none
  /-- The format each output of an affine map, a sum or the product of a leaky ReLU is rounded
  to, after `format` (default: none, kept as summed). -/
  output : Option String := none
  /-- `"flush"` if subnormal results may be flushed to zero; `"keep"` (the default) if not. -/
  subnormals : Option String := none
  /-- The operations, in order (those of `net-graph-bounds`). -/
  nodes : Array GraphOpLit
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

/-- Whether one cell passes: every operation met its conditions and the propagated box of the
output, rounding included, lies inside the claimed one. -/
def graphFloatCellOk (P : Prec) (ops : List GOp) (c : List Rat × List Rat) (A B : List Rat) :
    Bool :=
  let r := gBoundsF P ops c.1.toArray c.2.toArray
  r.1 && decide (Within r.2.1.toList r.2.2.toList A B)

/-- The check: one positive split per input, and every cell passes. -/
def GraphFloatCheck (P : Prec) (ops : List GOp) (l u : List Rat) (ks : List Nat)
    (A B : List Rat) : Prop :=
  ks.length = l.length ∧ (∀ k ∈ ks, 0 < k) ∧
    ∀ c ∈ cells l u ks, graphFloatCellOk P ops c A B = true

instance (P : Prec) (ops : List GOp) (l u : List Rat) (ks : List Nat) (A B : List Rat) :
    Decidable (GraphFloatCheck P ops l u ks A B) := by
  unfold GraphFloatCheck; infer_instance

/-- A verified `net-graph-float-bounds` certificate. -/
structure VerifiedGraphFloat where
  /-- The names of the formats of the products, the sums and the outputs. -/
  names : String × String × Option String
  /-- Whether subnormal results may be flushed to zero. -/
  flush : Bool
  /-- The precisions. -/
  P : Prec
  /-- The operations. -/
  ops : List GOp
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
  /-- Whether the training range was checked. -/
  trained : Bool
  /-- **Proof** of the check. -/
  ok : GraphFloatCheck P ops l u ks A B

/-- The operations without a floating-point model here: their value depends on a library's
exponential, whose accuracy is not proved. -/
def noFloatModel : List String := ["sigmoid", "tanh", "softmax"]

/-- What an operation's conditions are about, for the report. -/
def floatWhat : GOp → String
  | .affine .. => "a product, a partial sum or an output may exceed the largest number of its \
      format, or a row is too long for the precision of its sums"
  | .add .. => "a sum may exceed the largest number of its format (or the two vectors differ in \
      length)"
  | .leaky .. => "a product slope · x may exceed the largest number of its format"
  | .maxpool .. => "an empty group"
  | _ => "no floating-point model"

/-- Say why a cell fails: the first operation whose conditions fail, or the first output
bound. -/
def graphFloatWhy (P : Prec) (ops : List GOp) (c : List Rat × List Rat) (A B : List Rat) :
    Except String Unit := do
  let cell := s!"the cell from {c.1.map showShort} to {c.2.map showShort}"
  let mut bs : Array (Array Rat × Array Rat) := #[(c.1.toArray, c.2.toArray)]
  for op in ops, k in [0:ops.length] do
    unless op.okF P bs do throw s!"nodes[{k}]: on {cell}, {floatWhat op}"
    bs := bs.push (op.boxF P bs)
  let r := gBoundsF P ops c.1.toArray c.2.toArray
  for a in r.2.1, b in r.2.2, alo in A, bhi in B, j in [0:A.length] do
    unless decide (alo ≤ a) do
      throw s!"outputLow[{j}]: the propagated bound {showShort a} on {cell}, rounding \
        included, is below the claimed {showShort alo}; a finer split (splits) may tighten it"
    unless decide (b ≤ bhi) do
      throw s!"outputHigh[{j}]: the propagated bound {showShort b} on {cell}, rounding \
        included, is above the claimed {showShort bhi}; a finer split (splits) may tighten it"

/-- Validate a raw `net-graph-float-bounds` certificate. -/
def verifyGraphFloat (c : GraphFloatLit) : Except String VerifiedGraphFloat := do
  unless c.kind = "net-graph-float-bounds" do
    throw s!"kind: expected \"net-graph-float-bounds\", got \"{c.kind}\""
  let fmt := c.format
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
  let n := c.inputLow.size
  unless 0 < n do throw "inputLow: at least one input"
  unless 0 < c.nodes.size do throw "nodes: at least one operation"
  checkVector "inputLow" c.inputLow n
  checkVector "inputHigh" c.inputHigh n
  let mut sizes : Array Nat := #[n]
  let mut ops : Array GOp := #[]
  for o in c.nodes, k in [0:c.nodes.size] do
    if noFloatModel.contains o.op then
      throw s!"nodes[{k}].op: \"{o.op}\" is refused in floating point: its value depends on \
        the library's exponential, whose accuracy is not proved (net-graph-bounds bounds it \
        over the real numbers)"
    let (op, m) ← readOp k o sizes
    ops := ops.push op
    sizes := sizes.push m
  let width := sizes.back!
  checkVector "outputLow" c.outputLow width
  checkVector "outputHigh" c.outputHigh width
  let l := ratList c.inputLow
  let u := ratList c.inputHigh
  for a in l, b in u, j in [0:n] do
    unless decide (a ≤ b) do throw s!"inputHigh[{j}]: {showShort b} is below inputLow[{j}]"
  let ks := (c.splits.getD (Array.replicate n 1)).toList
  unless ks.length = n do throw s!"splits: {ks.length} values for {n} inputs"
  unless ks.all (0 < ·) do throw "splits: every value must be at least 1"
  let trained ← match c.training with
    | none => pure false
    | some t => do
      let train := t.toList.map ratList
      unless decide (TrainingCovers train l u) do
        throw "inputLow, inputHigh: the box goes outside the range of the training inputs \
          (a network is not validated there)"
      pure true
  let A := ratList c.outputLow
  let B := ratList c.outputHigh
  if hok : GraphFloatCheck P ops.toList l u ks A B then
    pure ⟨(pn, fmt, c.output), flush, P, ops.toList, l, u, ks, A, B, trained, hok⟩
  else
    for cell in cells l u ks do graphFloatWhy P ops.toList cell A B
    throw "internal: bounds"

/-- `verifyGraphFloat` of a certificate's JSON value. -/
def verifyGraphFloatOfJson (j : Json) : Except String VerifiedGraphFloat := do
  let cert ← fromJson? (α := GraphFloatLit) j
  verifyGraphFloat cert

/-- Parse a JSON string and `verifyGraphFloat` it. -/
def verifyGraphFloatJson (s : String) : Except String VerifiedGraphFloat := do
  let j ← Json.parse s
  verifyGraphFloatOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetGraphFloat

open Englib.Run Englib.Cert

/-- Checks `net-graph-float-bounds` certificates. -/
def checkGraphFloat : KindCheck := .json fun j => do
  let V ← verifyGraphFloatOfJson j
  let (pn, fmt, out) := V.names
  let run := if pn == fmt && out.isNone then s!"run in {fmt}"
    else s!"products {if pn == "exact" then "exact" else "in " ++ pn}, sums in {fmt}" ++
      (match out with | some o => s!", outputs rounded to {o}" | none => "")
  let prods := if pn == "exact" then "computes every product of an affine map exactly"
    else s!"rounds every product of an affine map to nearest in {pn}"
  let (affOut, elemOut) := match out with
    | some o => (s!", each output once more in {o}", s!", in {o}, or in {fmt} then in {o}")
    | none => ("", "")
  let sub := if V.flush then "may flush subnormal results to zero"
    else "does not flush subnormal numbers to zero"
  pure ("bounded",
    s!"  ({run}, sums in any order; {V.ops.length} operations, \
      {(Englib.NeuralNet.cells V.l V.u V.ks).length} cells\
      {if V.trained then "; within the training range" else ""}; ",
    [s!"the program {prods}, rounds every partial sum of an affine map to nearest in \
        {fmt}{affOut}, every entry of a sum of two vectors and every product of a leaky ReLU \
        to nearest in {fmt}{elemOut} ({sub}, no other intermediate format, no approximate \
        operations), and computes ReLU and max pooling exactly",
      "the operations are those of the deployed network (the checker trusts them)",
      "whether the network is an accurate model is a validation question"] ++
    (if V.trained then [] else ["inputs like those of the training (give `training`)"]))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "net-graph-float-bounds", check := checkGraphFloat,
    help := "  kind = net-graph-float-bounds: a network graph run in floating point maps every\n" ++
      "    input of a box into the claimed bounds (sigmoid, tanh, softmax refused)\n" }]

end Englib.Cert.Kinds.CoreNeuralNetGraphFloat
