/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetGraphFloat
public import Englib.Cert.Core.NeuralNetGraphProof
public import Englib.Core.NeuralNet.GraphDeployed.Defs

/-!
# Properties of network graphs as run in floating point (JSON)

A `net-graph-deployed` certificate is a `net-graph-proof` with the precisions of
`net-graph-float-bounds`: its claims are about the outputs that the device computes
(`Englib.Core.NeuralNet.GraphDeployed`), for every rounding that the model allows and every order
of the sums:

```json
{ "kind": "net-graph-deployed", "format": "binary16",
  "nodes": [ { "op": "conv2d", ... }, { "op": "relu" }, { "op": "dense", ... } ],
  "inputLow": [...], "inputHigh": [...],
  "objective": [-1, 1, 0], "bound": 0,
  "proof": [ {"ranges": true}, {"backward": [{}]} ] }
```

`format`, `products`, `output`, `subnormals` and `library` are those of `net-graph-float-bounds`,
all the rest is that of `net-graph-proof`. The checker bounds the rounding errors of each operation
and carries them back with the claim.

## Main definitions

* `Cert.VerifiedGraphDeployed`, `Cert.verifyGraphDeployedJson`.

## Main statements

* `Cert.VerifiedGraphDeployed.holds`, `holds_any` (in
  `Englib.Cert.Core.NeuralNetGraphDeployed.Meaning`): **every output that the network may compute,
  at every input of the box, meets the claims**.

## Tags

certificate, JSON, neural network, convolution, floating point, rounding error
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet

/-- Raw (untrusted) `net-graph-deployed` certificate. -/
structure GraphDeployedLit where
  /-- Must be `"net-graph-deployed"`. -/
  kind : String
  /-- The format of the sums. -/
  format : String
  /-- The format of the products, or `"exact"` (default: `format`). -/
  products : Option String := none
  /-- The format each output is rounded to, after `format` (default: none). -/
  output : Option String := none
  /-- `"flush"` if subnormal results may be flushed to zero; `"keep"` (the default) if not. -/
  subnormals : Option String := none
  /-- The declared accuracy of the library (an assumption), needed by `sigmoid`, `tanh` and
  `softmax`. -/
  library : Option LibraryLit := none
  /-- The operations, in order. -/
  nodes : Array GraphOpLit
  /-- Lower ends of the input box. -/
  inputLow : Array RatLit
  /-- Upper ends of the input box. -/
  inputHigh : Array RatLit
  /-- The weights `c` of the outputs in the claim `c · y ≤ bound` (or give `claims` or `anyOf`). -/
  objective : Option (Array RatLit) := none
  /-- The bound of the claim. -/
  bound : Option RatLit := none
  /-- Further claims, all to be proved. -/
  claims : Option (Array ReluClaimLit) := none
  /-- Claims of which every run must meet at least one, in place of the others. -/
  anyOf : Option (Array ReluAnyLit) := none
  /-- The proof tree, in preorder. -/
  proof : Array GraphStepLit
  /-- A name for the network or the property (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- A verified `net-graph-deployed` certificate. -/
structure VerifiedGraphDeployed where
  /-- The names of the formats of the products, the sums and the outputs. -/
  names : String × String × Option String
  /-- Whether subnormal results may be flushed to zero. -/
  flush : Bool
  /-- The precisions. -/
  P : Prec
  /-- The declared accuracy of the library (an assumption, not checked). -/
  L : Lib
  /-- The query. -/
  Q : GraphProof.Query
  /-- The proof tree. -/
  t : GraphProof.Tree
  /-- **Proof**: the check passes. -/
  ok : GraphProof.checkF P L Q t = true

/-- Validate a raw `net-graph-deployed` certificate. -/
def verifyGraphDeployed (c : GraphDeployedLit) : Except String VerifiedGraphDeployed := do
  unless c.kind = "net-graph-deployed" do
    throw s!"kind: expected \"net-graph-deployed\", got \"{c.kind}\""
  let (names, flush, P, L) ← readRun c.format c.products c.output c.subnormals c.library
  let (Q, t) ← readGraphQuery { c with } (needsLibrary L)
  if h : GraphProof.checkF P L Q t = true then
    return ⟨names, flush, P, L, Q, t, h⟩
  else
    let ar := GraphProof.arithF P L
    let mut bs : GraphProof.Boxes := #[(Q.lo, Q.hi)]
    for op in Q.ops, k in [0:Q.ops.size] do
      match ar.step (GraphProof.intRows op) bs op with
      | some r => bs := bs.push r.1
      | none => throw s!"nodes[{k}]: on the input box, {floatWhat op}"
    graphProofWhy ar Q t
    throw "the check failed"

/-- `verifyGraphDeployed` of a certificate's JSON value. -/
def verifyGraphDeployedOfJson (j : Json) : Except String VerifiedGraphDeployed := do
  let cert ← fromJson? (α := GraphDeployedLit) j
  verifyGraphDeployed cert

/-- Parse a JSON string and `verifyGraphDeployed` it. -/
def verifyGraphDeployedJson (s : String) : Except String VerifiedGraphDeployed := do
  let j ← Json.parse s
  verifyGraphDeployedOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetGraphDeployed

open Englib.Run Englib.Cert

/-- Checks `net-graph-deployed` certificates. -/
def checkGraphDeployed : KindCheck := .json fun j => do
  let V ← verifyGraphDeployedOfJson j
  let claim := if !V.Q.any.isEmpty then s!"at least one of the {V.Q.any.length} claims of anyOf"
    else if V.Q.claims.length = 1 then "the claim"
    else s!"each of the {V.Q.claims.length} claims"
  let (run, libs, model) := runEvidence V.names V.flush V.L V.Q.ops.toList
  let assumed := if libs.isEmpty then "" else "ASSUMING the declared library accuracy, "
  pure ("proved",
    s!"  ({assumed}every input in the box gives, {run} and with its sums in any order, an output \
      that meets {claim}; {V.Q.ops.size} operations, {graphLeaves V.t} leaves; ",
    libs ++ [model,
      "the operations and weights are those of the deployed network (the checker trusts them)",
      "the input box is that of the numbers the network reads: the rounding of a measurement \
        before that is not included",
      "whether the network is an accurate model is a validation question",
      "the input box covers the inputs the network will see"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "net-graph-deployed", check := checkGraphDeployed,
    help := "  kind = net-graph-deployed: linear claims on the outputs of a network graph\n" ++
      "    (convolutions, residual connections, pooling) as run in floating point, at every\n" ++
      "    input of a box\n" }]

end Englib.Cert.Kinds.CoreNeuralNetGraphDeployed
