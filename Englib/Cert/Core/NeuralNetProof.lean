/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNet
public import Englib.Core.NeuralNet.Farkas.Defs

/-!
# Proofs of properties of ReLU networks by case splits (JSON)

A `relu-proof` certificate claims that every input of a box gives an output `y` of a feed-forward
ReLU network with `objective · y ≤ bound`. Its proof is a tree of case splits on the phases of
neurons, with Farkas multipliers at each leaf, as produced by search-based verifiers such as
Reluplex and Marabou (`Englib.Core.NeuralNet.Farkas`). Unlike `relu-bounds`, this can prove any
property that holds, given enough splits.

```json
{ "kind": "relu-proof",
  "layers": [ { "weights": [[...], ...], "bias": [...] }, ... ],
  "inputLow": [...], "inputHigh": [...],
  "objective": [...], "bound": {"num": 3, "den": 2},
  "nodes": [ {"split": [0, 1]},
             {"leaf": [{"fact": [0, 1, 0], "m": {"num": 1, "den": 1}}, ...]},
             {"leaf": [...]} ] }
```

`nodes` lists the tree in preorder: a split on neuron `j` of layer `ℓ` (`"split": [ℓ, j]`) is
followed by its inactive case (`z ≤ 0`) and then its active case (`z ≥ 0`). A leaf lists
multipliers: `fact` is `[kind, ℓ, j]` with kind 0 the affine map of layer `ℓ`, output `j`
(`z = W x + b`, any sign), 1 `a ≥ z` (`m ≥ 0`), 2 the triangle `a ≤ u (z − l) / (u − l)`
(`m ≥ 0`, for `l < 0 < u`), 3 `a = z` for an active neuron (any sign).

## Main definitions

* `Cert.ReluProofLit`, `Cert.VerifiedReluProof`, `Cert.verifyReluProofJson`.

## Main statements

* `Cert.VerifiedReluProof.holds` (in `Englib.Cert.Core.NeuralNetProof.Meaning`): **every input in
  the box meets the claim**, for the network in exact arithmetic.

## Tags

certificate, JSON, neural network, ReLU, Reluplex, Marabou, Farkas, proof production
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet Englib.NeuralNet.Farkas

/-- A multiplier of a leaf. -/
structure ReluMultLit where
  /-- The fact: `[kind, layer, neuron]`. -/
  fact : Array Nat
  /-- The multiplier. -/
  m : RatLit
  deriving FromJson, ToJson

/-- A node of the proof tree: a split or a leaf. -/
structure ReluNodeLit where
  /-- A case split on `[layer, neuron]`; its inactive case follows, then its active case. -/
  split : Option (Array Nat) := none
  /-- A leaf: its multipliers. -/
  leaf : Option (Array ReluMultLit) := none
  deriving FromJson, ToJson

/-- Raw (untrusted) `relu-proof` certificate. -/
structure ReluProofLit where
  /-- Must be `"relu-proof"`. -/
  kind : String
  /-- The layers. -/
  layers : Array NetLayerLit
  /-- Lower ends of the input box. -/
  inputLow : Array RatLit
  /-- Upper ends of the input box. -/
  inputHigh : Array RatLit
  /-- The weights `c` of the outputs in the claim `c · y ≤ bound`. -/
  objective : Array RatLit
  /-- The bound of the claim. -/
  bound : RatLit
  /-- The proof tree, in preorder. -/
  nodes : Array ReluNodeLit
  /-- A name for the network or the property (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- A verified `relu-proof` certificate. -/
structure VerifiedReluProof where
  /-- The query. -/
  Q : Query
  /-- The proof tree. -/
  t : PTree
  /-- **Proof**: the check passes. -/
  ok : check (prep Q) t = true

/-- The tree from its preorder list, from node `i`: the tree and the next node. -/
def reluTree (nodes : Array ReluNodeLit) : Nat → Nat → Except String (PTree × Nat)
  | 0, _ => throw "nodes: the tree is too deep (a split without its two cases?)"
  | fuel + 1, i => do
    let some nd := nodes[i]? | throw s!"nodes: node {i} is missing (a split needs two cases)"
    match nd.split, nd.leaf with
    | some s, none =>
      unless s.size = 2 do throw s!"nodes[{i}].split: give [layer, neuron]"
      let (t0, k) ← reluTree nodes fuel (i + 1)
      let (t1, k') ← reluTree nodes fuel k
      return (.split s[0]! s[1]! t0 t1, k')
    | none, some es =>
      let mut out : List (Nat × Nat × Nat × Rat) := []
      for e in es.reverse, r in [0:es.size] do
        unless e.fact.size = 3 do
          throw s!"nodes[{i}].leaf[{es.size - 1 - r}].fact: give [kind, layer, neuron]"
        checkVector s!"nodes[{i}].leaf[{es.size - 1 - r}].m" #[e.m] 1
        out := (e.fact[0]!, e.fact[1]!, e.fact[2]!, e.m.toRat) :: out
      return (.leaf out, i + 1)
    | _, _ => throw s!"nodes[{i}]: give either split or leaf"

/-- Why a leaf fails (for messages). -/
def reluLeafError (P : Prep) (path : List (Nat × Nat × Bool)) (es : List (Nat × Nat × Nat × Rat)) :
    String :=
  match es.findIdx? (fun e => (entryForm P path e).isNone) with
  | some r =>
    let e := es[r]!
    s!"multiplier {r} (fact [{e.1}, {e.2.1}, {e.2.2.1}]) may not be used here: no such fact, a \
      negative multiplier for an inequality, a triangle for a neuron that is not unstable, or \
      a = z for a neuron that is not active"
  | none =>
    let fs := es.filterMap fun e => (entryForm P path e).map fun f => (e.2.2.2, f)
    s!"the rest d − c · y − Σ m · fact may be negative: its lower bound over the intervals \
      is {showShort ((rest P fs).low (bnd P path))}; split more neurons or improve the \
      multipliers"

/-- Validate a raw `relu-proof` certificate. -/
def verifyReluProof (cert : ReluProofLit) : Except String VerifiedReluProof := do
  unless cert.kind = "relu-proof" do
    throw s!"kind: expected \"relu-proof\", got \"{cert.kind}\""
  let n := cert.inputLow.size
  unless 0 < n do throw "inputLow: at least one input"
  unless 0 < cert.layers.size do throw "layers: at least one layer"
  checkVector "inputLow" cert.inputLow n
  checkVector "inputHigh" cert.inputHigh n
  let mut width := n
  for L in cert.layers, i in [0:cert.layers.size] do
    unless 0 < L.weights.size do throw s!"layers[{i}].weights: at least one row"
    for row in L.weights, r in [0:L.weights.size] do
      checkVector s!"layers[{i}].weights[{r}]" row width
    checkVector s!"layers[{i}].bias" L.bias L.weights.size
    width := L.weights.size
  checkVector "objective" cert.objective width
  checkVector "bound" #[cert.bound] 1
  let l := ratList cert.inputLow
  let u := ratList cert.inputHigh
  for a in l, b in u, j in [0:n] do
    unless decide (a ≤ b) do throw s!"inputHigh[{j}]: {showShort b} is below inputLow[{j}]"
  let net : List Layer := cert.layers.toList.map fun L =>
    { W := L.weights.toList.map ratList, b := ratList L.bias }
  let Q : Query := ⟨net, l, u, ratList cert.objective, cert.bound.toRat⟩
  let (t, k) ← reluTree cert.nodes (cert.nodes.size + 1) 0
  unless k = cert.nodes.size do
    throw s!"nodes: {cert.nodes.size - k} nodes after the end of the tree"
  let P := prep Q
  if h : check P t = true then
    return ⟨Q, t, h⟩
  else
    for (path, es) in leaves [] t, r in [0:(leaves [] t).length] do
      unless path.all (fun e => decide (e.1 + 1 < P.nL)) do
        throw s!"leaf {r}: a split on a neuron of the last layer (only hidden neurons are split)"
      unless leafOk P path es do
        let where_ := if path.isEmpty then "the root" else
          String.intercalate ", " (path.reverse.map fun e =>
            s!"layer {e.1} neuron {e.2.1} {if e.2.2 then "active" else "inactive"}")
        throw s!"leaf {r} ({where_}): {reluLeafError P path es}"
    throw "the check failed"

/-- Parse a JSON string and `verifyReluProof` it. -/
def verifyReluProofJson (s : String) : Except String VerifiedReluProof := do
  let j ← Json.parse s
  let cert ← fromJson? (α := ReluProofLit) j
  verifyReluProof cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetProof

open Englib.Run Englib.Cert

/-- Checks `relu-proof` certificates. -/
def checkReluProof : KindCheck := .simple fun contents => do
  let V ← verifyReluProofJson contents
  let nLeaves := (Englib.NeuralNet.Farkas.leaves [] V.t).length
  pure ("proved",
    s!"  (every input in the box gives objective · output ≤ {showShort V.Q.d}; \
      {V.Q.net.length} layers, {nLeaves} leaves; ",
    ["the network in exact arithmetic: floating-point inference rounds and needs a margin",
      "the weights are those of the deployed network (the checker trusts them)",
      "whether the network is an accurate model is a validation question",
      "the input box covers the inputs the network will see"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "relu-proof", check := checkReluProof }]

end Englib.Cert.Kinds.CoreNeuralNetProof
