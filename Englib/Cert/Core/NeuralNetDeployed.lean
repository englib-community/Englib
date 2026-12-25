/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetFloatGap
public import Englib.Cert.Core.NeuralNetProof
public import Englib.Cert.Core.NeuralNetQuantGap
public import Englib.Core.NeuralNet.Deployed.Defs

/-!
# A property of a ReLU network as deployed (JSON)

A `relu-deployed` certificate is a `relu-proof` certificate whose claims are about the network
**as it runs**, in floating point or in integers:

```json
{ "kind": "relu-deployed",
  "layers": [ { "weights": [[...], ...], "bias": [...] }, ... ],
  "inputLow": [...], "inputHigh": [...], "splits": [32, 4],
  "objective": [-1, 1], "bound": 0,
  "float": { "format": "binary16" }, "gap": [...],
  "nodes": [ {"split": [1, 0]}, {"leaf": [...]}, ... ] }
```

The checker proves that each output as deployed is within `gap[k]` of the exact one at every input
of the box, as `relu-float-gap` (`float`) or `quantized-net-gap` (`integers`) do on the box split
by `splits`; then, by the tree `nodes`, the stricter claim `objective · y ≤ bound − Σ
|objective_k| gap[k]` on the network in exact arithmetic. The claims, `claims`, `anyOf` and
`inputConstraints` are those of `relu-proof`.

`float` holds `format`, `products`, `output` and `subnormals` as in `relu-float-gap`. `integers`
holds `rounding`, `accumulatorBits`, `inputScale`, `inputZero`, `inputMin`, `inputMax`, `layers` and
`outputScales` as in `quantized-net-gap`; the reference network is `layers`, and the claims are
about the dequantised outputs.

## Main definitions

* `Cert.VerifiedReluDeployed`, `Cert.verifyReluDeployedJson`.

## Main statements

* `Cert.VerifiedReluDeployed.holds`, `holds_any` (in `Englib.Cert.Core.NeuralNetDeployed.Meaning`):
  **every input in the input set gives, as deployed, outputs that meet the claims**.

## Tags

certificate, JSON, neural network, ReLU, floating point, quantisation, deployment
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet Englib.NeuralNet.Farkas

/-- The floating-point arithmetic of a deployed network, as in `relu-float-gap`. -/
structure DeployedFloatLit where
  /-- The format of the sums. -/
  format : String
  /-- The format of the products, or `"exact"` (default: `format`). -/
  products : Option String := none
  /-- The format each output of a layer is rounded to (default: none). -/
  output : Option String := none
  /-- `"flush"` or `"keep"` (the default). -/
  subnormals : Option String := none
  deriving FromJson, ToJson

/-- The integer network deployed, as in `quantized-net-gap`. -/
structure DeployedIntLit where
  /-- The rounding of the requantisation and of the input. -/
  rounding : String
  /-- The bits of the accumulator, sign included (default 32). -/
  accumulatorBits : Option Nat := none
  /-- The scale of the input. -/
  inputScale : RatLit
  /-- The zero point of the input (default: the `inputZero` of the first layer). -/
  inputZero : Option RatLit := none
  /-- The least quantised input. -/
  inputMin : RatLit
  /-- The greatest quantised input. -/
  inputMax : RatLit
  /-- The quantised layers. -/
  layers : Array QuantLayerLit
  /-- The scale of the output of each layer. -/
  outputScales : Array RatLit
  deriving FromJson, ToJson

/-- Raw (untrusted) `relu-deployed` certificate. -/
structure ReluDeployedLit where
  /-- Must be `"relu-deployed"`. -/
  kind : String
  /-- The layers of the network in exact arithmetic. -/
  layers : Array NetLayerLit
  /-- Lower ends of the input box. -/
  inputLow : Array RatLit
  /-- Upper ends of the input box. -/
  inputHigh : Array RatLit
  /-- Number of equal parts along each input, for the gaps (default 1). -/
  splits : Option (Array Nat) := none
  /-- The weights of the outputs in the claim (or give `claims` or `anyOf`). -/
  objective : Option (Array RatLit) := none
  /-- The bound of the claim, on the outputs as deployed. -/
  bound : Option RatLit := none
  /-- Linear constraints on the input, beyond the box (optional). -/
  inputConstraints : Option (Array ReluConLit) := none
  /-- Further claims on the outputs as deployed (optional). -/
  claims : Option (Array ReluClaimLit) := none
  /-- Claims on the outputs as deployed of which at least one must hold (optional). -/
  anyOf : Option (Array ReluAnyLit) := none
  /-- The floating-point arithmetic of the deployed network (or give `integers`). -/
  float : Option DeployedFloatLit := none
  /-- The integer network deployed (or give `float`). -/
  integers : Option DeployedIntLit := none
  /-- Claimed bound on the distance of each output as deployed from the exact one. -/
  gap : Array RatLit
  /-- The proof tree of the stricter claims on the exact network, as in `relu-proof`. -/
  nodes : Array ReluNodeLit
  /-- A name for the network or the property (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- How the network is deployed, with the proof of its gaps. -/
inductive Deployment where
  /-- In floating point. -/
  | float (V : VerifiedReluFloatGap)
  /-- In integers. -/
  | integers (V : VerifiedQuantGap)

namespace Deployment

/-- The network in exact arithmetic that the deployed one is compared with. -/
def net : Deployment → List Layer
  | .float V => V.I.net
  | .integers V => V.net.map (·.ref)

/-- Lower ends of the box where the gaps hold. -/
def lo : Deployment → List Rat
  | .float V => V.I.l
  | .integers V => V.l

/-- Upper ends of the box where the gaps hold. -/
def hi : Deployment → List Rat
  | .float V => V.I.u
  | .integers V => V.u

/-- The gaps of the outputs. -/
def gap : Deployment → List Rat
  | .float V => V.G
  | .integers V => V.G

end Deployment

/-- A verified `relu-deployed` certificate. -/
structure VerifiedReluDeployed where
  /-- The proof of the stricter claims on the exact network. -/
  P : VerifiedReluProof
  /-- The deployed network and its gaps. -/
  D : Deployment
  /-- The claims on the outputs as deployed, all to hold (none with `any`). -/
  claims : List (List Rat × Rat)
  /-- The claims on the outputs as deployed of which at least one must hold. -/
  any : List AnyClaim
  /-- **Proof**: the gaps are about the network and the box of the proof. -/
  same : D.net = P.Q.net ∧ D.lo = P.Q.lo ∧ D.hi = P.Q.hi
  /-- **Proof**: the claims on the exact network cover those on the deployed one. -/
  covers : Deployed.claimsOk D.gap claims (Farkas.claims P.Q P.X) = true ∧
    Deployed.anyOk D.gap any P.X.any = true

/-- The bound of a claim on the exact network: `d − Σ |c_k| gap_k`. -/
def deployedLess (G : List Rat) (c : Array RatLit) (d : RatLit) : RatLit :=
  let r := d.toRat - absDot (ratList c) G
  ⟨r.num, r.den⟩

/-- Validate a raw `relu-deployed` certificate. -/
def verifyReluDeployed (c : ReluDeployedLit) : Except String VerifiedReluDeployed := do
  unless c.kind = "relu-deployed" do
    throw s!"kind: expected \"relu-deployed\", got \"{c.kind}\""
  let D ← match c.float, c.integers with
    | some f, none =>
      pure (Deployment.float (← verifyReluFloatGap
        { kind := "relu-float-gap", format := f.format, products := f.products, output := f.output,
          subnormals := f.subnormals, layers := c.layers, inputLow := c.inputLow,
          inputHigh := c.inputHigh, splits := c.splits, gap := c.gap }))
    | none, some q =>
      pure (Deployment.integers (← verifyQuantGap
        { kind := "quantized-net-gap", rounding := q.rounding,
          accumulatorBits := q.accumulatorBits, inputScale := q.inputScale,
          inputZero := q.inputZero, inputMin := q.inputMin, inputMax := q.inputMax,
          layers := q.layers, outputScales := q.outputScales, reference := c.layers,
          inputLow := c.inputLow, inputHigh := c.inputHigh, splits := c.splits, gap := c.gap }))
    | _, _ => throw "float, integers: give one of them, the arithmetic of the deployed network"
  let G := D.gap
  if let some d := c.bound then checkVector "bound" #[d] 1
  for cl in c.claims.getD #[], i in [0:(c.claims.getD #[]).size] do
    checkVector s!"claims[{i}].bound" #[cl.bound] 1
  for cl in c.anyOf.getD #[], i in [0:(c.anyOf.getD #[]).size] do
    checkVector s!"anyOf[{i}].bound" #[cl.bound] 1
  let exact : ReluProofLit :=
    { kind := "relu-proof", layers := c.layers, inputLow := c.inputLow, inputHigh := c.inputHigh,
      objective := c.objective,
      bound := c.bound.map (deployedLess G (c.objective.getD #[])),
      inputConstraints := c.inputConstraints,
      claims := c.claims.map fun a => a.map fun cl =>
        { cl with bound := deployedLess G cl.objective cl.bound },
      anyOf := c.anyOf.map fun a => a.map fun cl =>
        { cl with bound := deployedLess G (cl.objective.getD #[]) cl.bound },
      nodes := c.nodes, name := c.name }
  let P ← match verifyReluProof exact with
    | .ok P => pure P
    | .error e => throw s!"{e} (each bound is lowered by the gaps, Σ |objective_k| gap_k, for the \
        network in exact arithmetic)"
  let first := match c.objective, c.bound with
    | some a, some d => [(ratList a, d.toRat)]
    | _, _ => []
  let claims := first ++ (c.claims.getD #[]).toList.map fun cl =>
    (ratList cl.objective, cl.bound.toRat)
  let any : List AnyClaim := (c.anyOf.getD #[]).toList.map fun cl =>
    { a := ratList (cl.inputs.getD #[]), c := ratList (cl.objective.getD #[]),
      d := cl.bound.toRat, strict := cl.strict.getD false }
  if hs : D.net = P.Q.net ∧ D.lo = P.Q.lo ∧ D.hi = P.Q.hi then
    if hc : Deployed.claimsOk D.gap claims (Farkas.claims P.Q P.X) = true ∧
        Deployed.anyOk D.gap any P.X.any = true then
      return ⟨P, D, claims, any, hs, hc⟩
    else throw "internal: the claims on the exact network do not cover those on the deployed one"
  else throw "internal: the gaps are about another network or box"

/-- `verifyReluDeployed` of a certificate's JSON value. -/
def verifyReluDeployedOfJson (j : Json) : Except String VerifiedReluDeployed := do
  let cert ← fromJson? (α := ReluDeployedLit) j
  verifyReluDeployed cert

/-- Parse a JSON string and `verifyReluDeployed` it. -/
def verifyReluDeployedJson (s : String) : Except String VerifiedReluDeployed := do
  let j ← Json.parse s
  verifyReluDeployedOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetDeployed

open Englib.Run Englib.Cert

/-- Checks `relu-deployed` certificates. -/
def checkReluDeployed : KindCheck := .json fun j => do
  let V ← verifyReluDeployedOfJson j
  let (nLeaves, nLemmas) := reluCount V.P.t
  let (how, evidence) := match V.D with
    | .float F =>
      let (pn, fmt, out) := F.names
      let prods := if pn == "exact" then "computes every product exactly"
        else s!"rounds every product to nearest in {pn}"
      let outs := match out with
        | some o => s!", rounds each output of a layer to nearest in {o}"
        | none => ""
      let sub := if F.flush then "may flush subnormal results to zero"
        else "does not flush subnormal numbers to zero"
      (s!"run in floating point, sums in {fmt} in any order",
        [s!"the program {prods}, rounds every sum to nearest in {fmt}{outs} ({sub}, no other \
            intermediate format, no approximate operations), and computes max(0, x) for ReLU",
          "the inputs are numbers the program reads exactly (rounding them is not covered)"])
    | .integers Q =>
      (s!"run in integers, {Q.bits}-bit accumulators, its outputs dequantised",
        [s!"the runtime quantises each input as clamp(inputMin, inputMax, inputZero + \
            R(x / inputScale)) and computes each output as clamp(outputMin, outputMax, outputZero \
            + R(multiplier · (bias + Σ weights · (x − inputZero)))), R rounding {Q.rounding}"])
  let claim := if !V.any.isEmpty then s!"at least one of the {V.any.length} claims of anyOf"
    else if V.claims.length = 1 then "the claim" else s!"each of the {V.claims.length} claims"
  pure ("proved",
    s!"  (every input of the input set gives outputs that meet {claim}, {how}; \
      {V.P.Q.net.length} layers, {nLeaves} leaves, {nLemmas} lemmas; ",
    evidence ++
      ["the weights are those of the deployed network (the checker trusts them)",
        "whether the network is an accurate model is a validation question",
        "the input set (box and constraints) covers the inputs the network will see"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "relu-deployed", check := checkReluDeployed,
    help := "  kind = relu-deployed: linear claims on the outputs of a ReLU network as it\n" ++
      "    runs, in floating point or in integers, at every input of a box\n" }]

end Englib.Cert.Kinds.CoreNeuralNetDeployed
