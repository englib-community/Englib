/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNet
public import Englib.Core.NeuralNet.Farkas.Defs
public import Englib.Core.NeuralNet.ReluGraph.Defs

/-!
# Proofs of properties of ReLU networks by case splits (JSON)

A `relu-proof` certificate claims that every input of a box (cut, if given, by linear constraints
`a · x ≤ b`: a polytope) gives an output `y` of a feed-forward ReLU network with
`objective · y ≤ bound` (and each further claim of `claims`). Its proof is a tree of case splits,
lemmas and leaves, with Farkas multipliers at each leaf and lemma, of the shape that search-based
verifiers can produce (`Englib.Core.NeuralNet.Farkas`). Unlike `relu-bounds`, this can prove any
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
(any sign), where `[l, u]` is the interval of `z` at that node; 4 (`[4, 0, i]`) input constraint
`i`, `a_i · x ≤ b_i` (`m ≥ 0`).

Two kinds of node hold a **backward bound**, which the checker computes by itself, going back
through the layers from the claim to the inputs. At a neuron it replaces `A · max(0, z)` by a line
`d z + k`, which is below it on the interval of `z` for any slope `d`, with the best constant `k`:
- `{"ranges": true}`, followed by its subtree, narrows the intervals of all the hidden neurons that
  way, layer by layer;
- `{"backward": [{...}]}` is a leaf, with one entry per claim (one entry with `anyOf`). An entry may
  be empty; it may give slopes better than the checker's own, `neurons` (for each hidden layer, some
  of its neurons, in increasing order) and `slopes` (theirs), and the multipliers of the input
  constraints, `constraints`, and of the claims of `anyOf`, `weights` (1 each by default).

Optional: `inputConstraints`, a list of `{"a": [...], "b": r}` (each `a · x ≤ b`); `claims`, a
list of `{"objective": [...], "bound": r}` proved as well (with `objective` and `bound` given or
not: the claims are then theirs first, followed by `claims`). With several claims a leaf is
`{"leaves": [[...], [...], ...]}`, one list of multipliers per claim, in order; `"leaf": [...]`
gives those of the first claim only (the others must then hold with no multipliers).

Or `anyOf` in place of all these claims: a list of claims of which every input must meet **at least
one**, `{"objective": [...], "bound": r}` for `objective · y ≤ bound`, with optional `inputs`
(weights of the inputs: `inputs · x + objective · y ≤ bound`) and `strict` (`<`). The proof is by
contradiction: every leaf and lemma may suppose that the input breaks all of them, fact
`[5, 0, i]` (claim `i` is broken: `inputs · x + objective · y ≥ bound`, `m ≥ 0`), and a leaf
(`"leaf"`) gives multipliers whose sum of facts is negative over the intervals, or at most 0 when
one of them breaks a claim that is not strict.

## Main definitions

* `Cert.ReluProofLit`, `Cert.VerifiedReluProof`, `Cert.verifyReluProofJson`.

## Main statements

* `Cert.VerifiedReluProof.holds` (in `Englib.Cert.Core.NeuralNetProof.Meaning`): **every input in
  the box that meets the input constraints meets every claim**, for the network in exact
  arithmetic.
* `Cert.VerifiedReluProof.holds_any`: **with `anyOf`, every such input meets at least one of its
  claims**.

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

/-- A backward bound for one claim. -/
structure ReluBackLit where
  /-- For each hidden layer, the neurons whose slope is given, in increasing order. -/
  neurons : Option (Array (Array Nat)) := none
  /-- Their slopes. -/
  slopes : Option (Array (Array RatLit)) := none
  /-- The weights of the claims of `anyOf` (default: 1 each). -/
  weights : Option (Array RatLit) := none
  /-- The multipliers of the input constraints (default: 0 each). -/
  constraints : Option (Array RatLit) := none
  deriving FromJson, ToJson

/-- A node of the proof tree: a split, a lemma, the ranges, or a leaf. -/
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
  /-- A leaf: its multipliers (for the first claim). -/
  leaf : Option (Array ReluMultLit) := none
  /-- A leaf with several claims: the multipliers of each claim, in order. -/
  leaves : Option (Array (Array ReluMultLit)) := none
  /-- A leaf proved by backward bounds, one per claim, in order. -/
  backward : Option (Array ReluBackLit) := none
  /-- `true`: the intervals of the hidden neurons are narrowed by backward bounds; the subtree
  follows. -/
  ranges : Option Bool := none
  deriving FromJson, ToJson

/-- A linear constraint `a · x ≤ b` on the input. -/
structure ReluConLit where
  /-- Its weights, one per input. -/
  a : Array RatLit
  /-- Its bound. -/
  b : RatLit
  deriving FromJson, ToJson

/-- A claim `objective · y ≤ bound` on the output. -/
structure ReluClaimLit where
  /-- The weights of the outputs. -/
  objective : Array RatLit
  /-- The bound. -/
  bound : RatLit
  deriving FromJson, ToJson

/-- One of the claims of `anyOf`: `inputs · x + objective · y ≤ bound`. -/
structure ReluAnyLit where
  /-- The weights of the outputs (default: none, a claim on the input alone). -/
  objective : Option (Array RatLit) := none
  /-- The weights of the inputs (default: none, a claim on the output alone). -/
  inputs : Option (Array RatLit) := none
  /-- The bound. -/
  bound : RatLit
  /-- Whether the inequality is strict, `<` (default false). -/
  strict : Option Bool := none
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
  /-- The weights `c` of the outputs in the claim `c · y ≤ bound` (or give `claims`). -/
  objective : Option (Array RatLit) := none
  /-- The bound of the claim. -/
  bound : Option RatLit := none
  /-- Linear constraints on the input, beyond the box (optional). -/
  inputConstraints : Option (Array ReluConLit) := none
  /-- Further claims, all to be proved (optional). -/
  claims : Option (Array ReluClaimLit) := none
  /-- Claims of which every input must meet at least one, in place of `objective`, `bound` and
  `claims` (optional). -/
  anyOf : Option (Array ReluAnyLit) := none
  /-- The proof tree, in preorder. -/
  nodes : Array ReluNodeLit
  /-- A name for the network or the property (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- A verified `relu-proof` certificate. -/
structure VerifiedReluProof where
  /-- The query. -/
  Q : Query
  /-- The input constraints and further claims. -/
  X : Extra
  /-- The proof tree. -/
  t : PTree
  /-- **Proof**: the check passes. -/
  ok : ReluGraph.check Q X t = true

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

/-- A backward bound, for `na` claims of `anyOf`. -/
def reluBack (what : String) (na : Nat) (b : ReluBackLit) : Except String Back := do
  let ns := b.neurons.getD #[]
  let ds := b.slopes.getD #[]
  unless ns.size = ds.size do
    throw s!"{what}: neurons and slopes list {ns.size} and {ds.size} layers"
  let mut sl : Slopes := #[]
  for n in ns, d in ds, i in [0:ns.size] do
    checkVector s!"{what}.slopes[{i}]" d n.size
    unless (List.range (n.size - 1)).all fun k => n[k]! < n[k + 1]! do
      throw s!"{what}.neurons[{i}]: give them in increasing order"
    sl := sl.push (n.toList.zip (ratList d))
  if let some w := b.weights then checkVector s!"{what}.weights" w na
  if let some m := b.constraints then checkVector s!"{what}.constraints" m m.size
  return { slopes := sl, any := (b.weights.map ratList).getD (List.replicate na 1),
           con := (b.constraints.map ratList).getD [] }

/-- The tree from its preorder list, from node `i`: the tree and the next node (`nc` claims: a
`leaves` or `backward` node gives one entry per claim; `na` claims of `anyOf`). -/
def reluTree (nodes : Array ReluNodeLit) (nc : Nat) (na : Nat := 0) :
    Nat → Nat → Except String (PTree × Nat)
  | 0, _ => throw "nodes: the tree is too deep (a split without its two cases?)"
  | fuel + 1, i => do
    let some nd := nodes[i]? | throw s!"nodes: node {i} is missing (a split needs two cases)"
    if nd.backward.isSome || nd.ranges.isSome then
      if nd.split.isSome || nd.lemma.isSome || nd.leaf.isSome || nd.leaves.isSome then
        throw s!"nodes[{i}]: give one of split, lemma, ranges, leaf, leaves or backward"
      match nd.backward, nd.ranges with
      | some bs, none =>
        unless bs.size = nc do
          throw s!"nodes[{i}].backward: one entry per claim ({nc}), got {bs.size}"
        let mut out : List Back := []
        for b in bs.reverse, r in [0:bs.size] do
          out := (← reluBack s!"nodes[{i}].backward[{bs.size - 1 - r}]" na b) :: out
        return (.back out, i + 1)
      | none, some true =>
        let (t, k) ← reluTree nodes nc na fuel (i + 1)
        return (.ranges t, k)
      | _, _ => throw s!"nodes[{i}]: ranges is true, on a node of its own"
    match nd.split, nd.lemma, nd.leaf, nd.leaves with
    | some s, none, none, none =>
      let k ← reluKey i "split" nd s
      let v := (nd.value.map RatLit.toRat).getD 0
      if let some r := nd.value then checkVector s!"nodes[{i}].value" #[r] 1
      let (t0, k0) ← reluTree nodes nc na fuel (i + 1)
      let (t1, k1) ← reluTree nodes nc na fuel k0
      return (.split k v t0 t1, k1)
    | none, some s, none, none =>
      let k ← reluKey i "lemma" nd s
      let (up, r) ← match nd.atMost, nd.atLeast with
        | some r, none => pure (true, r)
        | none, some r => pure (false, r)
        | _, _ => throw s!"nodes[{i}]: a lemma gives either atMost or atLeast"
      checkVector s!"nodes[{i}].{if up then "atMost" else "atLeast"}" #[r] 1
      let es ← reluMults s!"nodes[{i}].proof" (nd.proof.getD #[])
      let (t, k1) ← reluTree nodes nc na fuel (i + 1)
      return (.lemma k up r.toRat es t, k1)
    | none, none, some es, none =>
      return (.leaf (← reluMults s!"nodes[{i}].leaf" es), i + 1)
    | none, none, none, some ess =>
      unless ess.size = nc do
        throw s!"nodes[{i}].leaves: one list of multipliers per claim ({nc}), got {ess.size}"
      let mut out : List (List (Nat × Nat × Nat × Rat)) := []
      for es in ess.reverse, r in [0:ess.size] do
        out := (← reluMults s!"nodes[{i}].leaves[{ess.size - 1 - r}]" es) :: out
      return (.leaves out, i + 1)
    | _, _, _, _ => throw s!"nodes[{i}]: give one of split, lemma, ranges, leaf, leaves or backward"

/-- The name of a variable, for messages. -/
def reluKeyName (k : Englib.NeuralNet.Farkas.Key) : String :=
  if k.1 % 2 = 1 then s!"z of layer {k.1 / 2} neuron {k.2}"
  else if k.1 = 0 then s!"input {k.2}"
  else s!"a of layer {k.1 / 2 - 1} neuron {k.2}"

/-- Where each check of `obls` comes from, in the same order (`n` claims). -/
def reluWhere (n : Nat) : List String → PTree → List String
  | path, .leaf _ => leafWhere path
  | path, .leaves _ => leafWhere path
  | path, .back _ => leafWhere path
  | path, .ranges t => reluWhere n path t
  | path, .split k v t0 t1 =>
    reluWhere n (s!"{reluKeyName k} ≤ {showShort v}" :: path) t0 ++
      reluWhere n (s!"{reluKeyName k} ≥ {showShort v}" :: path) t1
  | path, .lemma k up v _ t =>
    let fact := s!"{reluKeyName k} {if up then "≤" else "≥"} {showShort v}"
    s!"the lemma {fact} at {reluPath path}" :: reluWhere n (fact :: path) t
where
  /-- The checks of a leaf: one per claim. -/
  leafWhere (path : List String) : List String :=
    if n = 1 then [s!"the leaf at {reluPath path}"]
    else (List.range n).map fun i => s!"claim {i} at the leaf at {reluPath path}"
  /-- A path, from the root. -/
  reluPath (path : List String) : String :=
    if path.isEmpty then "the root" else String.intercalate ", " path.reverse

/-- The numbers of leaves and of lemmas of a tree. -/
def reluCount : PTree → Nat × Nat
  | .leaf _ => (1, 0)
  | .leaves _ => (1, 0)
  | .back _ => (1, 0)
  | .ranges t => reluCount t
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
      signs, a = z for a neuron whose z may be negative, an input constraint that is not \
      [4, 0, i] with i a constraint and m ≥ 0, or a broken claim that is not [5, 0, i] with i a \
      claim of anyOf and m ≥ 0"
  | none =>
    let fs := es.filterMap (entryForm P B)
    s!"the rest t − Σ m · fact may be negative: its lower bound over the intervals is \
      {showShort ((rest t fs).low B.get)}; split more, add lemmas or improve the multipliers"

/-- Why something to check fails: at least one claim of `anyOf` (no form), or a claim or lemma. The
refusal of multipliers that are allowed but do not suffice is marked "not proved". -/
def reluOblError (P : Prep) (where' : String) (o : Obl) : String :=
  let bad (es : List Entry) := es.any fun e => (entryForm P o.1 e).isNone
  match o.2 with
  | .farkas (some t) es =>
    let e := s!"{where'}: {reluLeafError P o.1 t es}"
    if bad es then e else notProved e
  | .farkas none es =>
    if bad es then s!"{where'}: {reluLeafError P o.1 ⟨[], 0⟩ es}"
    else
      let r := (rest ⟨[], 0⟩ (es.filterMap (entryForm P o.1))).low o.1.get
      notProved s!"{where'}: the multipliers do not exclude an input that breaks every claim of \
        anyOf: Σ m · fact may reach {showShort (-r)}, which must be below 0, or 0 with a positive \
        multiplier on a broken claim that is not strict; split more, add lemmas or improve the \
        multipliers"
  | .back i b =>
    if b.con.any (fun m => decide (m < 0)) || b.any.any (fun m => decide (m < 0)) then
      s!"{where'}: weights and constraints must be at least 0"
    else
      let r := match i with
        | some i => let cd := P.cl.getD i ([], 0); b.low P o.1 cd.1 [] cd.2
        | none => let q := combo (b.outs P); b.low P o.1 q.1 (combo (b.inps P)).1 q.2
      notProved s!"{where'}: the backward bound leaves room for {showShort r}, which must be at \
        least 0{if i.isNone then " (above 0 unless a claim is not strict)" else ""}; split more or \
        give better slopes"

/-- The claims of `anyOf`, for `n` inputs and `width` outputs. -/
def reluAny (n width : Nat) (cls : Array ReluAnyLit) : Except String (List AnyClaim) := do
  let mut out : List AnyClaim := []
  for cl in cls.reverse, r in [0:cls.size] do
    let i := cls.size - 1 - r
    if cl.objective.isNone && cl.inputs.isNone then
      throw s!"anyOf[{i}]: give objective, inputs or both"
    if let some c := cl.objective then checkVector s!"anyOf[{i}].objective" c width
    if let some a := cl.inputs then checkVector s!"anyOf[{i}].inputs" a n
    checkVector s!"anyOf[{i}].bound" #[cl.bound] 1
    out := { a := ratList (cl.inputs.getD #[]), c := ratList (cl.objective.getD #[]),
             d := cl.bound.toRat, strict := cl.strict.getD false } :: out
  return out

/-- The network given by `layers`, for `n` inputs, and its number of outputs. -/
def reluNet (layers : Array NetLayerLit) (n : Nat) : Except String (List Layer × Nat) := do
  let mut width := n
  for L in layers, i in [0:layers.size] do
    unless 0 < L.weights.size do throw s!"layers[{i}].weights: at least one row"
    for row in L.weights, r in [0:L.weights.size] do
      checkVector s!"layers[{i}].weights[{r}]" row width
    checkVector s!"layers[{i}].bias" L.bias L.weights.size
    width := L.weights.size
  return (layers.toList.map fun L => { W := L.weights.toList.map ratList, b := ratList L.bias },
    width)

/-- Validate a raw `relu-proof` certificate. -/
def verifyReluProof (cert : ReluProofLit) : Except String VerifiedReluProof := do
  unless cert.kind = "relu-proof" do
    throw s!"kind: expected \"relu-proof\", got \"{cert.kind}\""
  let n := cert.inputLow.size
  unless 0 < n do throw "inputLow: at least one input"
  unless 0 < cert.layers.size do throw "layers: at least one layer"
  checkVector "inputLow" cert.inputLow n
  checkVector "inputHigh" cert.inputHigh n
  let (net, width) ← reluNet cert.layers n
  let first ← match cert.objective, cert.bound with
    | some c, some d =>
      checkVector "objective" c width
      checkVector "bound" #[d] 1
      pure [(ratList c, d.toRat)]
    | none, none => pure []
    | _, _ => throw "objective, bound: give both or neither"
  let mut more : List (List Rat × Rat) := []
  let cls := cert.claims.getD #[]
  for cl in cls.reverse, r in [0:cls.size] do
    let i := cls.size - 1 - r
    checkVector s!"claims[{i}].objective" cl.objective width
    checkVector s!"claims[{i}].bound" #[cl.bound] 1
    more := (ratList cl.objective, cl.bound.toRat) :: more
  let any ← reluAny n width (cert.anyOf.getD #[])
  let (c, d, others) ← match first ++ more, cert.anyOf with
    | (c, d) :: rest, none => pure (c, d, rest)
    | [], none => throw "objective: give objective and bound, claims, or anyOf"
    | [], some a =>
      if a.isEmpty then throw "anyOf: at least one claim (none could hold)"
      pure ([], 0, [])
    | _ :: _, some _ =>
      throw "anyOf: it replaces objective, bound and claims; give one or the other"
  let cons := cert.inputConstraints.getD #[]
  for con in cons, i in [0:cons.size] do
    checkVector s!"inputConstraints[{i}].a" con.a n
    checkVector s!"inputConstraints[{i}].b" #[con.b] 1
  let X : Extra := ⟨cons.toList.map (fun c => ratList c.a), cons.toList.map (fun c => c.b.toRat),
    others, any⟩
  let l := ratList cert.inputLow
  let u := ratList cert.inputHigh
  for a in l, b in u, j in [0:n] do
    unless decide (a ≤ b) do throw s!"inputHigh[{j}]: {showShort b} is below inputLow[{j}]"
  let Q : Query := ⟨net, l, u, c, d⟩
  let (t, k) ← reluTree cert.nodes (others.length + 1) any.length (cert.nodes.size + 1) 0
  unless k = cert.nodes.size do
    throw s!"nodes: {cert.nodes.size - k} nodes after the end of the tree"
  if h : ReluGraph.check Q X t = true then
    return ⟨Q, X, t, h⟩
  else
    let P := prep Q X
    let os := obls P P.B0 t
    for o in os, w in reluWhere (if any.isEmpty then P.cl.size else 1) [] t do
      unless oblOk P o do throw (reluOblError P w o)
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
  let nCon := min V.X.A.length V.X.b.length
  let inputs := if nCon = 0 then "every input in the box"
    else s!"every input in the box that meets the {nCon} input constraints"
  let claim := if !V.X.any.isEmpty then s!"at least one of the {V.X.any.length} claims of anyOf"
    else if V.X.more.isEmpty then s!"objective · output ≤ {showShort V.Q.d}"
    else s!"each of the {V.X.more.length + 1} claims"
  pure ("proved",
    s!"  ({inputs} gives {claim}; \
      {V.Q.net.length} layers, {nLeaves} leaves, {nLemmas} lemmas; ",
    ["the network in exact arithmetic: floating-point inference rounds and needs a margin",
      "the weights are those of the deployed network (the checker trusts them)",
      "whether the network is an accurate model is a validation question",
      "the input set (box and constraints) covers the inputs the network will see"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "relu-proof", check := checkReluProof }]

end Englib.Cert.Kinds.CoreNeuralNetProof
