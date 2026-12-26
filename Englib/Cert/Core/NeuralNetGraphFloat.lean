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
**`sigmoid`, `tanh` and `softmax` are refused** unless the certificate declares the accuracy of
the library they need, in the optional field `"library"`:

```json
"library": { "exp": 1, "sigmoid": 4, "tanh": 4, "subtractMax": true }
```

each a number `c` (a fraction above 0) of unit roundoffs of `format`: the library is
**assumed** to return, for an exact value `r`, a number within `c (u |r| + η)` of `r` (1 for a
correctly rounded function, `2 k` for one documented to be within `k` units in the last place).
`mul`, `square` and `reciprocal` round each exact result as an entry of an `add`; `exp` needs `exp`,
`sin` needs `sin` and `cos` needs `cos`.
`sigmoid` needs `sigmoid` or `exp` (then `1 / (1 + e^(−x))`, the sum and the quotient rounded in
`format`), `tanh` needs `tanh`, `softmax` needs `exp` (each input less the largest, rounded,
unless `subtractMax` is false; the exponentials summed in any order; each quotient rounded). The
result then **depends on that declared accuracy, which the checker cannot verify**. The checker
propagates boxes widened by the rounding error of each operation, on each cell of an optional
split of the input box, and checks that no rounded result can overflow.

## Main definitions

* `Cert.GraphFloatLit`, `Cert.VerifiedGraphFloat`, `Cert.verifyGraphFloatJson`.

## Main statements

* `Cert.VerifiedGraphFloat.mem` (in `Englib.Cert.Core.NeuralNetGraphFloat.Meaning`): **every
  input in the box gives, in floating point, outputs within the claimed bounds**, if the library
  meets its declared accuracy.

## Tags

certificate, JSON, neural network, convolution, residual network, floating point, rounding error
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet
open Englib.Float (Fmt)

/-- Raw (untrusted) declared accuracy of the library (`NeuralNet.Lib`): each a number of unit
roundoffs of the format of the sums. -/
structure LibraryLit where
  /-- The error of the exponential. -/
  exp : Option RatLit := none
  /-- The error of a library sigmoid (used instead of the exponential for `sigmoid`). -/
  sigmoid : Option RatLit := none
  /-- The error of the hyperbolic tangent. -/
  tanh : Option RatLit := none
  /-- Whether the softmax subtracts the largest input first (default `true`). -/
  subtractMax : Option Bool := none
  /-- The error of the sine. -/
  sin : Option RatLit := none
  /-- The error of the cosine. -/
  cos : Option RatLit := none
  deriving FromJson, ToJson, Repr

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
  /-- The declared accuracy of the library (an assumption), needed by `sigmoid`, `tanh` and
  `softmax`. -/
  library : Option LibraryLit := none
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
def graphFloatCellOk (P : Prec) (L : Lib) (ops : List GOp) (c : List Rat × List Rat)
    (A B : List Rat) : Bool :=
  let r := gBoundsF P L ops c.1.toArray c.2.toArray
  r.1 && decide (Within r.2.1.toList r.2.2.toList A B)

/-- The check: one positive split per input, and every cell passes. -/
def GraphFloatCheck (P : Prec) (L : Lib) (ops : List GOp) (l u : List Rat) (ks : List Nat)
    (A B : List Rat) : Prop :=
  ks.length = l.length ∧ (∀ k ∈ ks, 0 < k) ∧
    ∀ c ∈ cells l u ks, graphFloatCellOk P L ops c A B = true

instance (P : Prec) (L : Lib) (ops : List GOp) (l u : List Rat) (ks : List Nat)
    (A B : List Rat) : Decidable (GraphFloatCheck P L ops l u ks A B) := by
  unfold GraphFloatCheck; infer_instance

/-- A verified `net-graph-float-bounds` certificate. -/
structure VerifiedGraphFloat where
  /-- The names of the formats of the products, the sums and the outputs. -/
  names : String × String × Option String
  /-- Whether subnormal results may be flushed to zero. -/
  flush : Bool
  /-- The precisions. -/
  P : Prec
  /-- The declared accuracy of the library (an assumption, not checked). -/
  L : Lib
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
  ok : GraphFloatCheck P L ops l u ks A B

/-- The operations without a floating-point model here unless the accuracy of the library is
declared: their value depends on a library whose accuracy is not proved. -/
def noFloatModel : List String := ["sigmoid", "tanh", "softmax", "exp", "sin", "cos"]

/-- Whether the library `L` declares what the operation named `op` needs: `exp` or `sigmoid`
for `sigmoid`, `tanh` for `tanh`, `sin` for `sin`, `cos` for `cos`, `exp` for `softmax` and `exp`
(any other operation needs nothing). -/
def libHas (L : Lib) : String → Bool
  | "sigmoid" => L.sigmoid.isSome || L.exp.isSome
  | "tanh" => L.tanh.isSome
  | "softmax" | "exp" => L.exp.isSome
  | "sin" => L.sin.isSome
  | "cos" => L.cos.isSome
  | _ => true

/-- What the operation named `op` needs from `library`, for the report. -/
def libNeeds : String → String
  | "sigmoid" => "\"exp\" or \"sigmoid\""
  | "tanh" => "\"tanh\""
  | "sin" => "\"sin\""
  | "cos" => "\"cos\""
  | _ => "\"exp\""

/-- What an operation's conditions are about, for the report. -/
def floatWhat : GOp → String
  | .affine .. => "a product, a partial sum or an output may exceed the largest number of its \
      format, or a row is too long for the precision of its sums"
  | .add .. => "a sum may exceed the largest number of its format (or the two vectors differ in \
      length)"
  | .leaky .. => "a product slope · x may exceed the largest number of its format"
  | .maxpool .. => "an empty group"
  | .relu .. => "none"
  | .sigmoid .. => "the library's exponential may overflow (e^(-x) above the largest number of \
      the format), the denominator 1 + e^(-x) may overflow, or a declared accuracy is below 0 \
      or above 1/u"
  | .tanh .. => "a declared accuracy is below 0, or the result may exceed the largest number \
      of the output format"
  | .mul .. | .square .. => "a product may exceed the largest number of its format (or the two \
      vectors differ in length)"
  | .recip .. => "the interval of an input holds 0, or a reciprocal may exceed the largest number \
      of its format"
  | .exp .. => "the library's exponential may overflow, or a declared accuracy is below 0 or \
      above 1/u"
  | .sin .. | .cos .. => "a declared accuracy is below 0, or the result may exceed the largest \
      number of the output format"
  | .softmax .. | .softrows .. => "an exponential or the sum of the exponentials may overflow, the \
      sum may come near 0 with the declared accuracy and the rounding of its terms, the vector \
      is too long for the precision of the sums, or a declared accuracy is below 0 or above 1/u"

/-- Say why a cell fails: the first operation whose conditions fail, or the first output
bound. -/
def graphFloatWhy (P : Prec) (L : Lib) (ops : List GOp) (c : List Rat × List Rat)
    (A B : List Rat) : Except String Unit := do
  let cell := s!"the cell from {c.1.map showShort} to {c.2.map showShort}"
  let mut bs : Array (Array Rat × Array Rat) := #[(c.1.toArray, c.2.toArray)]
  for op in ops, k in [0:ops.length] do
    unless op.okF P L bs do throw s!"nodes[{k}]: on {cell}, {floatWhat op}"
    bs := bs.push (op.boxF P L bs)
  let r := gBoundsF P L ops c.1.toArray c.2.toArray
  for a in r.2.1, b in r.2.2, alo in A, bhi in B, j in [0:A.length] do
    unless decide (alo ≤ a) do
      throw s!"outputLow[{j}]: the propagated bound {showShort a} on {cell}, rounding \
        included, is below the claimed {showShort alo}; a finer split (splits) may tighten it"
    unless decide (b ≤ bhi) do
      throw s!"outputHigh[{j}]: the propagated bound {showShort b} on {cell}, rounding \
        included, is above the claimed {showShort bhi}; a finer split (splits) may tighten it"

/-- The precisions and the library of a network run in floating point, from the names of a
certificate: the names (products, sums, outputs), whether subnormal results may be flushed to zero,
the precisions, and the declared accuracy of the library. -/
def readRun (format : String) (products output subnormals : Option String)
    (library : Option LibraryLit) :
    Except String ((String × String × Option String) × Bool × Prec × Lib) := do
  let fmt := format
  let names := "\"binary16\", \"binary32\", \"binary64\", \"bfloat16\", \"e5m2\" or \"e4m3\""
  let flush ← match subnormals with
    | none | some "keep" => pure false
    | some "flush" => pure true
    | some x => throw s!"subnormals: expected \"keep\" or \"flush\", got \"{x}\""
  let some F := fmtOfName flush fmt | throw s!"format: expected {names}, got \"{fmt}\""
  let pn := products.getD fmt
  let prod ← if pn == "exact" then pure none else match fmtOfName flush pn with
    | some G => pure (some G)
    | none => throw s!"products: expected \"exact\" or {names}, got \"{pn}\""
  let out ← match output with
    | none => pure none
    | some o => match fmtOfName flush o with
      | some G => pure (some G)
      | none => throw s!"output: expected {names}, got \"{o}\""
  let P : Prec := ⟨prod, F, out⟩
  let lib := library.getD {}
  let acc (what : String) : Option RatLit → Except String (Option Rat)
    | none => pure none
    | some r => do
      let q := r.toRat
      unless decide (0 < q) do
        throw s!"library.{what}: {showShort q} is not above 0 (an exact result is impossible: \
          the model would have no run, and the claim would say nothing)"
      pure (some q)
  let lexp ← acc "exp" lib.exp
  let lsig ← acc "sigmoid" lib.sigmoid
  let ltanh ← acc "tanh" lib.tanh
  let lsin ← acc "sin" lib.sin
  let lcos ← acc "cos" lib.cos
  let L : Lib := ⟨lexp, lsig, ltanh, lib.subtractMax.getD true, lsin, lcos⟩
  return ((pn, fmt, output), flush, P, L)

/-- Refuse the operation named `op`, number `k`, if it needs a library accuracy that `L` does not
declare. -/
def needsLibrary (L : Lib) (k : Nat) (op : String) : Except String Unit :=
  if noFloatModel.contains op && !libHas L op then
    throw s!"nodes[{k}].op: \"{op}\" is refused in floating point: its value depends on \
      the library, whose accuracy is not proved (net-graph-bounds bounds it over the real \
      numbers); declare the library's accuracy in library.{libNeeds op} to have it \
      assumed"
  else pure ()

/-- Validate a raw `net-graph-float-bounds` certificate. -/
def verifyGraphFloat (c : GraphFloatLit) : Except String VerifiedGraphFloat := do
  unless c.kind = "net-graph-float-bounds" do
    throw s!"kind: expected \"net-graph-float-bounds\", got \"{c.kind}\""
  let (names, flush, P, L) ← readRun c.format c.products c.output c.subnormals c.library
  let n := c.inputLow.size
  unless 0 < n do throw "inputLow: at least one input"
  unless 0 < c.nodes.size do throw "nodes: at least one operation"
  checkVector "inputLow" c.inputLow n
  checkVector "inputHigh" c.inputHigh n
  let mut sizes : Array Nat := #[n]
  let mut ops : Array GOp := #[]
  for o in c.nodes, k in [0:c.nodes.size] do
    needsLibrary L k o.op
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
  if hok : GraphFloatCheck P L ops.toList l u ks A B then
    pure ⟨names, flush, P, L, ops.toList, l, u, ks, A, B, trained, hok⟩
  else
    for cell in cells l u ks do graphFloatWhy P L ops.toList cell A B
    throw "internal: bounds"

/-- `verifyGraphFloat` of a certificate's JSON value. -/
def verifyGraphFloatOfJson (j : Json) : Except String VerifiedGraphFloat := do
  let cert ← fromJson? (α := GraphFloatLit) j
  verifyGraphFloat cert

/-- Parse a JSON string and `verifyGraphFloat` it. -/
def verifyGraphFloatJson (s : String) : Except String VerifiedGraphFloat := do
  let j ← Json.parse s
  verifyGraphFloatOfJson j

/-- What the report of a network run in floating point says: how it runs, what it assumes of the
library, and what the program must do. -/
def runEvidence (names : String × String × Option String) (flush : Bool) (L : Lib)
    (ops : List GOp) : String × List String × String :=
  let (pn, fmt, out) := names
  let run := if pn == fmt && out.isNone then s!"run in {fmt}"
    else s!"products {if pn == "exact" then "exact" else "in " ++ pn}, sums in {fmt}" ++
      (match out with | some o => s!", outputs rounded to {o}" | none => "")
  let prods := if pn == "exact" then "computes every product of an affine map exactly"
    else s!"rounds every product of an affine map to nearest in {pn}"
  let (affOut, elemOut) := match out with
    | some o => (s!", each output once more in {o}", s!", in {o}, or in {fmt} then in {o}")
    | none => ("", "")
  let sub := if flush then "may flush subnormal results to zero"
    else "does not flush subnormal numbers to zero"
  let uses (p : Englib.NeuralNet.GOp → Bool) := ops.any p
  let usesSig := uses fun | .sigmoid _ => true | _ => false
  let usesTanh := uses fun | .tanh _ => true | _ => false
  let usesSoft := uses fun | .softmax _ | .softrows _ _ => true | _ => false
  let usesExp := uses fun | .exp _ => true | _ => false
  let usesSin := uses fun | .sin _ => true | _ => false
  let usesCos := uses fun | .cos _ => true | _ => false
  let usesProduct := uses fun | .mul _ _ | .square _ | .recip _ => true | _ => false
  let units (q : Rat) (r : String) := s!"within c (u |r| + η) of its exact value r = {r}, \
    with c = {showShort q} and the unit roundoff u and the absolute error η of {fmt}"
  let expUnits (q : Rat) := s!"at least 0 and {units q "e^x"} where e^x does not overflow"
  let libOut := match out with
    | some o => s!", its result rounded to nearest in {o}"
    | none => ""
  let shift := if L.shift then "subtracts the largest input from each, rounded,"
    else "does not subtract the largest input,"
  let caveat := " (declared in library: an assumption the checker cannot verify, on which the \
    bounds depend)"
  let libs : List String :=
    (match usesSig, L.sigmoid, L.exp with
      | true, some q, _ => [s!"the library's sigmoid is {units q "σ(x)"}{libOut}"]
      | true, none, some q => [s!"the library's exponential is {expUnits q}, and \
          the sigmoid is computed as 1 / (1 + e^(-x)), the sum and the quotient rounded to \
          nearest in {fmt}{elemOut}"]
      | _, _, _ => []) ++
    (match usesTanh, L.tanh with
      | true, some q => [s!"the library's tanh is {units q "tanh x"}{libOut}"]
      | _, _ => []) ++
    (match usesSoft, L.exp with
      | true, some q => [s!"the library's exponential is {expUnits q}, and the \
          softmax {shift} takes the exponentials, sums them in any order and divides each by \
          the sum, rounded to nearest in {fmt}{elemOut}"]
      | _, _ => []) ++
    (match usesExp, L.exp with
      | true, some q => [s!"the library's exponential is {expUnits q}{libOut}"]
      | _, _ => []) ++
    (match usesSin, L.sin with
      | true, some q => [s!"the library's sine is {units q "sin x"}{libOut}"]
      | _, _ => []) ++
    (match usesCos, L.cos with
      | true, some q => [s!"the library's cosine is {units q "cos x"}{libOut}"]
      | _, _ => [])
  (run, libs.map (· ++ caveat),
    s!"the program {prods}, rounds every partial sum of an affine map to nearest in \
        {fmt}{affOut}, every entry of a sum of two vectors and every product of a leaky ReLU\
        {if usesProduct then ", every product of two nodes, square and reciprocal" else ""} \
        to nearest in {fmt}{elemOut} ({sub}, no other intermediate format, no approximate \
        operations), and computes ReLU and max pooling exactly")

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetGraphFloat

open Englib.Run Englib.Cert

/-- Checks `net-graph-float-bounds` certificates. -/
def checkGraphFloat : KindCheck := .json fun j => do
  let V ← verifyGraphFloatOfJson j
  let (run, libs, model) := runEvidence V.names V.flush V.L V.ops
  let assumed := if libs.isEmpty then "" else "; ASSUMING the declared library accuracy"
  pure ("bounded",
    s!"  ({run}, sums in any order; {V.ops.length} operations, \
      {(Englib.NeuralNet.cells V.l V.u V.ks).length} cells\
      {if V.trained then "; within the training range" else ""}{assumed}; ",
    libs ++ [model,
      "the operations are those of the deployed network (the checker trusts them)",
      "whether the network is an accurate model is a validation question"] ++
    (if V.trained then [] else ["inputs like those of the training (give `training`)"]))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "net-graph-float-bounds", check := checkGraphFloat,
    help := "  kind = net-graph-float-bounds: a network graph run in floating point maps every\n" ++
      "    input of a box into the claimed bounds (sigmoid, tanh, softmax only with a declared\n" ++
      "    library accuracy, assumed)\n" }]

end Englib.Cert.Kinds.CoreNeuralNetGraphFloat
