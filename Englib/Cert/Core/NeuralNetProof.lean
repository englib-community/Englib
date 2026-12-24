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
ReLU network with `objective · y ≤ bound`. Its proof is a tree of case splits, lemmas and leaves,
with Farkas multipliers at each leaf and lemma, of the shape that search-based verifiers can
produce (`Englib.Core.NeuralNet.Farkas`). Unlike `relu-bounds`, this can prove any
property that holds, given enough splits.

```json
{ "kind": "relu-proof",
  "layers": [ { "weights": [[...], ...], "bias": [...] }, ... ],
  "inputLow": [...], "inputHigh": [...],
  "objective": [...], "bound": 1.5,
  "nodes": [ {"lemma": [0, 2], "atLeast": -0.25, "proof": [...]},
             {"split": [0, 1]},
             {"leaf": [{"fact": [0, 1, 0], "m": 1}, ...]},
             {"leaf": [...]} ] }
```

`nodes` lists the tree in preorder. A split on a variable (`"split": [ℓ, j]`, by default `z`,
the output of the affine map of layer `ℓ`; `"var": "x"` for the input of layer `ℓ`) at `value`
(default 0) is followed by its case `≤ value` (for `z`, the inactive neuron), then its case
`≥ value`. A lemma (`"lemma": [ℓ, j]`, `atMost` or `atLeast`, and its `proof`) is followed by
the subtree that uses it. A leaf or a proof lists multipliers: `fact` is `[kind, ℓ, j]` with
kind 0 the affine map of layer `ℓ`, output `j` (`z = W x + b`, any sign), 1 `a ≥ z` (`m ≥ 0`),
2 the triangle `a ≤ u (z − l) / (u − l)` (`m ≥ 0`, for `l < 0 < u`), 3 `a = z` when `l ≥ 0`
(any sign), where `[l, u]` is the interval of `z` at that node.

## Main definitions

* `Cert.ReluProofLit`, `Cert.VerifiedReluProof`, `Cert.verifyReluProofJson`.

## Main statements

* `Cert.VerifiedReluProof.holds` (in `Englib.Cert.Core.NeuralNetProof.Meaning`): **every input in
  the box meets the claim**, for the network in exact arithmetic.

## Tags

certificate, JSON, neural network, ReLU, Farkas, proof production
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

/-- A node of the proof tree: a split, a lemma or a leaf. -/
structure ReluNodeLit where
  /-- A case split on the variable `[layer, neuron]`: `≤ value`, then `≥ value` (its two subtrees
  follow, in that order). -/
  split : Option (Array Nat) := none
  /-- A lemma on the variable `[layer, neuron]`: `atMost` or `atLeast`, proved by `proof`; its
  subtree follows. -/
  lemma : Option (Array Nat) := none
  /-- The variable of a split or lemma: `"z"` (default), the output of the affine map, or `"x"`,
  the input of the layer (for layer 0 an input of the network). -/
  var : Option String := none
  /-- Where a split cuts (default 0: the phases of a neuron). -/
  value : Option RatLit := none
  /-- The upper bound a lemma proves. -/
  atMost : Option RatLit := none
  /-- The lower bound a lemma proves. -/
  atLeast : Option RatLit := none
  /-- The multipliers proving a lemma. -/
  proof : Option (Array ReluMultLit) := none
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

/-- The multipliers of a leaf or a lemma. -/
def reluMults (what : String) (es : Array ReluMultLit) :
    Except String (List (Nat × Nat × Nat × Rat)) := do
  let mut out : List (Nat × Nat × Nat × Rat) := []
  for e in es.reverse, r in [0:es.size] do
    let i := es.size - 1 - r
    unless e.fact.size = 3 do throw s!"{what}[{i}].fact: give [kind, layer, neuron]"
    checkVector s!"{what}[{i}].m" #[e.m] 1
    out := (e.fact[0]!, e.fact[1]!, e.fact[2]!, e.m.toRat) :: out
  return out

/-- The variable named by a node. -/
def reluKey (i : Nat) (field : String) (nd : ReluNodeLit) (v : Array Nat) :
    Except String Englib.NeuralNet.Farkas.Key := do
  unless v.size = 2 do throw s!"nodes[{i}].{field}: give [layer, neuron]"
  match nd.var with
  | none | some "z" => return (2 * v[0]! + 1, v[1]!)
  | some "x" => return (2 * v[0]!, v[1]!)
  | some s => throw s!"nodes[{i}].var: \"z\" or \"x\", not \"{s}\""

/-- The tree from its preorder list, from node `i`: the tree and the next node. -/
def reluTree (nodes : Array ReluNodeLit) : Nat → Nat → Except String (PTree × Nat)
  | 0, _ => throw "nodes: the tree is too deep (a split without its two cases?)"
  | fuel + 1, i => do
    let some nd := nodes[i]? | throw s!"nodes: node {i} is missing (a split needs two cases)"
    match nd.split, nd.lemma, nd.leaf with
    | some s, none, none =>
      let k ← reluKey i "split" nd s
      let v := (nd.value.map RatLit.toRat).getD 0
      if let some r := nd.value then checkVector s!"nodes[{i}].value" #[r] 1
      let (t0, k0) ← reluTree nodes fuel (i + 1)
      let (t1, k1) ← reluTree nodes fuel k0
      return (.split k v t0 t1, k1)
    | none, some s, none =>
      let k ← reluKey i "lemma" nd s
      let (up, r) ← match nd.atMost, nd.atLeast with
        | some r, none => pure (true, r)
        | none, some r => pure (false, r)
        | _, _ => throw s!"nodes[{i}]: a lemma gives either atMost or atLeast"
      checkVector s!"nodes[{i}].{if up then "atMost" else "atLeast"}" #[r] 1
      let es ← reluMults s!"nodes[{i}].proof" (nd.proof.getD #[])
      let (t, k1) ← reluTree nodes fuel (i + 1)
      return (.lemma k up r.toRat es t, k1)
    | none, none, some es =>
      return (.leaf (← reluMults s!"nodes[{i}].leaf" es), i + 1)
    | _, _, _ => throw s!"nodes[{i}]: give one of split, lemma or leaf"

/-- The name of a variable, for messages. -/
def reluKeyName (k : Englib.NeuralNet.Farkas.Key) : String :=
  if k.1 % 2 = 1 then s!"z of layer {k.1 / 2} neuron {k.2}"
  else if k.1 = 0 then s!"input {k.2}"
  else s!"a of layer {k.1 / 2 - 1} neuron {k.2}"

/-- Where each check of `obls` comes from, in the same order. -/
def reluWhere : List String → PTree → List String
  | path, .leaf _ => [s!"the leaf at {reluPath path}"]
  | path, .split k v t0 t1 =>
    reluWhere (s!"{reluKeyName k} ≤ {showShort v}" :: path) t0 ++
      reluWhere (s!"{reluKeyName k} ≥ {showShort v}" :: path) t1
  | path, .lemma k up v _ t =>
    let fact := s!"{reluKeyName k} {if up then "≤" else "≥"} {showShort v}"
    s!"the lemma {fact} at {reluPath path}" :: reluWhere (fact :: path) t
where
  /-- A path, from the root. -/
  reluPath (path : List String) : String :=
    if path.isEmpty then "the root" else String.intercalate ", " path.reverse

/-- The numbers of leaves and of lemmas of a tree. -/
def reluCount : PTree → Nat × Nat
  | .leaf _ => (1, 0)
  | .split _ _ t0 t1 => let a := reluCount t0; let b := reluCount t1; (a.1 + b.1, a.2 + b.2)
  | .lemma _ _ _ _ t => let a := reluCount t; (a.1, a.2 + 1)

/-- Why a leaf or lemma fails (for messages). -/
def reluLeafError (P : Prep) (B : Englib.NeuralNet.Farkas.Bounds)
    (t : Englib.NeuralNet.Farkas.Form) (es : List (Nat × Nat × Nat × Rat)) : String :=
  match es.findIdx? (fun e => (entryForm P B e).isNone) with
  | some r =>
    let e := es[r]!
    s!"multiplier {r} (fact [{e.1}, {e.2.1}, {e.2.2.1}]) may not be used here: no such fact, a \
      negative multiplier for an inequality, a triangle for a neuron whose z is not of both \
      signs, or a = z for a neuron whose z may be negative"
  | none =>
    let fs := es.filterMap (entryForm P B)
    s!"the rest t − Σ m · fact may be negative: its lower bound over the intervals is \
      {showShort ((rest t fs).low B.get)}; split more, add lemmas or improve the multipliers"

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
    let os := obls P P.B0 t
    for o in os, w in reluWhere [] t do
      unless leafOk P o.1 o.2.1 o.2.2 do
        throw s!"{w}: {reluLeafError P o.1 o.2.1 o.2.2}"
    throw "the check failed"

/-- `verifyReluProof` of a certificate's JSON value. -/
def verifyReluProofOfJson (j : Json) : Except String VerifiedReluProof := do
  let cert ← fromJson? (α := ReluProofLit) j
  verifyReluProof cert

/-- Parse a JSON string and `verifyReluProof` it. -/
def verifyReluProofJson (s : String) : Except String VerifiedReluProof := do
  let j ← Json.parse s
  verifyReluProofOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetProof

open Englib.Run Englib.Cert

/-- Checks `relu-proof` certificates. -/
def checkReluProof : KindCheck := .json fun j => do
  let V ← verifyReluProofOfJson j
  let (nLeaves, nLemmas) := reluCount V.t
  pure ("proved",
    s!"  (every input in the box gives objective · output ≤ {showShort V.Q.d}; \
      {V.Q.net.length} layers, {nLeaves} leaves, {nLemmas} lemmas; ",
    ["the network in exact arithmetic: floating-point inference rounds and needs a margin",
      "the weights are those of the deployed network (the checker trusts them)",
      "whether the network is an accurate model is a validation question",
      "the input box covers the inputs the network will see"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "relu-proof", check := checkReluProof }]

end Englib.Cert.Kinds.CoreNeuralNetProof
