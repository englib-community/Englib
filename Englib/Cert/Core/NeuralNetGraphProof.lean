/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetGraph
public import Englib.Cert.Core.NeuralNetProof
public import Englib.Core.NeuralNet.GraphProof.Defs

/-!
# Properties of network graphs proved by case splits (JSON)

A `net-graph-proof` certificate claims linear properties of the outputs of a network graph
(convolutions, batch normalisations, residual connections, pooling, activations), for every input
of a box, with a proof by case splits and backward linear bounds
(`Englib.Core.NeuralNet.GraphProof`):

```json
{ "kind": "net-graph-proof",
  "nodes": [ { "op": "conv2d", ... }, { "op": "relu" }, { "op": "dense", ... } ],
  "inputLow": [...], "inputHigh": [...],
  "objective": [-1, 1, 0], "bound": 0,
  "proof": [ {"ranges": true},
             {"split": [1, 40]},
             {"backward": [{}]},
             {"backward": [{"slopes": [{"op": 1, "entries": [3, 7], "values": [0.25, -1.5]}]}]} ] }
```

`nodes` are the operations of `net-graph-bounds`; node 0 is the input and node `k + 1` the output
of `nodes[k]`. The claims, `objective` and `bound`, `claims` or `anyOf`, are those of `relu-proof`.
`proof` lists a tree in preorder: `{"ranges": true}`, followed by its subtree, narrows the boxes
of the nodes (it may have `slopes`, as below); `{"split": [i, j]}` cuts entry `j` of node `i` at
`value` (default 0) and is followed by the case `≤ value`, then the case `≥ value`;
`{"backward": [...]}` is a leaf, with an entry per claim (one with `anyOf`): some `slopes`, for
entries of the input of the ReLU `nodes[op]` (or, for a pooling, a softmax or a function such as the
sigmoid, the factors of the lines of some outputs; for a product, entries `2 j` and `2 j + 1` are
the slopes of output `j` for the first and the second factor), and
the `weights` of the claims of `anyOf` (1 each by default). The checker computes every bound.

## Main definitions

* `Cert.VerifiedGraphProof`, `Cert.verifyGraphProofJson`.

## Main statements

* `Cert.VerifiedGraphProof.holds`, `holds_any` (in `Englib.Cert.Core.NeuralNetGraphProof.Meaning`):
  **every real input of the box gives an output that meets the claims**.

## Tags

certificate, JSON, neural network, convolution, residual network, bound propagation
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet
open Englib.NeuralNet.Farkas (AnyClaim)

/-- Slopes for some entries of one operation. -/
structure GraphSlopesLit where
  /-- The operation: its index in `nodes`. -/
  op : Nat
  /-- The entries, in increasing order. -/
  entries : Array Nat
  /-- Their slopes. -/
  values : Array RatLit
  deriving FromJson, ToJson

/-- A backward bound for one claim. -/
structure GraphBackLit where
  /-- The slopes that differ from the checker's own. -/
  slopes : Option (Array GraphSlopesLit) := none
  /-- The weights of the claims of `anyOf` (default: 1 each). -/
  weights : Option (Array RatLit) := none
  deriving FromJson, ToJson

/-- A node of the proof tree. -/
structure GraphStepLit where
  /-- A case split on `[node, entry]`: `≤ value`, then `≥ value`. -/
  split : Option (Array Nat) := none
  /-- Where the split cuts (default 0). -/
  value : Option RatLit := none
  /-- `true`: the boxes of the nodes are narrowed by backward bounds; the subtree follows. -/
  ranges : Option Bool := none
  /-- With `ranges`: slopes for its backward bounds, the same for all of them. Those of use are the
  factors of a softmax. -/
  slopes : Option (Array GraphSlopesLit) := none
  /-- A leaf: a backward bound per claim. -/
  backward : Option (Array GraphBackLit) := none
  deriving FromJson, ToJson

/-- Raw (untrusted) `net-graph-proof` certificate. -/
structure GraphProofLit where
  /-- Must be `"net-graph-proof"`. -/
  kind : String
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
  /-- Claims of which every input must meet at least one, in place of the others. -/
  anyOf : Option (Array ReluAnyLit) := none
  /-- The proof tree, in preorder. -/
  proof : Array GraphStepLit
  /-- A name for the network or the property (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- A verified `net-graph-proof` certificate. -/
structure VerifiedGraphProof where
  /-- The query. -/
  Q : GraphProof.Query
  /-- The proof tree. -/
  t : GraphProof.Tree
  /-- **Proof**: the check passes. -/
  ok : GraphProof.check Q t = true

/-- Slopes for the entries of `nOps` operations. -/
def graphSlopes (what : String) (nOps : Nat) (ss : Array GraphSlopesLit) :
    Except String (Array (List (Nat × Rat))) := do
  let mut sl : Array (List (Nat × Rat)) := Array.replicate nOps []
  for s in ss, i in [0:ss.size] do
    let at_ := s!"{what}.slopes[{i}]"
    unless s.op < nOps do throw s!"{at_}.op: no operation {s.op}"
    checkVector s!"{at_}.values" s.values s.entries.size
    unless (List.range (s.entries.size - 1)).all fun k => s.entries[k]! < s.entries[k + 1]! do
      throw s!"{at_}.entries: give them in increasing order"
    unless (sl.getD s.op []).isEmpty do throw s!"{at_}.op: operation {s.op} is given twice"
    sl := sl.setIfInBounds s.op (s.entries.toList.zip (ratList s.values))
  return sl

/-- A backward bound, for `nOps` operations and `na` claims of `anyOf`. -/
def graphLeaf (what : String) (nOps na : Nat) (b : GraphBackLit) :
    Except String GraphProof.Leaf := do
  let sl ← graphSlopes what nOps (b.slopes.getD #[])
  if let some w := b.weights then checkVector s!"{what}.weights" w na
  return { slopes := sl, weights := (b.weights.map ratList).getD (List.replicate na 1) }

/-- The tree from its preorder list, from step `i`: the tree and the next step (`sizes` those of the
nodes, `nc` entries per leaf, `na` claims of `anyOf`). -/
def graphTree (steps : Array GraphStepLit) (sizes : Array Nat) (nc na : Nat) :
    Nat → Nat → Except String (GraphProof.Tree × Nat)
  | 0, _ => throw "proof: the tree is too deep (a split without its two cases?)"
  | fuel + 1, i => do
    let some st := steps[i]? | throw s!"proof: step {i} is missing (a split needs two cases)"
    match st.split, st.ranges, st.backward with
    | some s, none, none =>
      unless s.size = 2 do throw s!"proof[{i}].split: give [node, entry]"
      unless s[0]! < sizes.size ∧ s[1]! < sizes.getD s[0]! 0 do
        throw s!"proof[{i}].split: no entry {s[1]!} in node {s[0]!}"
      if let some r := st.value then checkVector s!"proof[{i}].value" #[r] 1
      let (t0, k0) ← graphTree steps sizes nc na fuel (i + 1)
      let (t1, k1) ← graphTree steps sizes nc na fuel k0
      return (.split s[0]! s[1]! ((st.value.map RatLit.toRat).getD 0) t0 t1, k1)
    | none, some true, none =>
      let sl ← match st.slopes with
        | none => pure #[]
        | some s => graphSlopes s!"proof[{i}]" (sizes.size - 1) s
      let (t, k) ← graphTree steps sizes nc na fuel (i + 1)
      return (.ranges t sl, k)
    | none, none, some bs =>
      unless bs.size = nc do
        throw s!"proof[{i}].backward: one entry per claim ({nc}), got {bs.size}"
      let mut out : List GraphProof.Leaf := []
      for b in bs.reverse, r in [0:bs.size] do
        out := (← graphLeaf s!"proof[{i}].backward[{bs.size - 1 - r}]" (sizes.size - 1) na b) :: out
      return (.leaf out, i + 1)
    | _, _, _ => throw s!"proof[{i}]: give one of split, ranges (true) or backward"

/-- Where each check of `obls` comes from, in the same order (`n` claims). -/
def graphWhere (n : Nat) (path : List String) : GraphProof.Tree → List String
  | .leaf _ =>
    let p := if path.isEmpty then "the root" else String.intercalate ", " path.reverse
    if n = 1 then [s!"the leaf at {p}"]
    else (List.range n).map fun i => s!"claim {i} at the leaf at {p}"
  | .split i j v t0 t1 =>
    graphWhere n (s!"node {i} entry {j} ≤ {showShort v}" :: path) t0 ++
      graphWhere n (s!"node {i} entry {j} ≥ {showShort v}" :: path) t1
  | .ranges t _ => graphWhere n path t

/-- The number of leaves of a tree. -/
def graphLeaves : GraphProof.Tree → Nat
  | .leaf _ => 1
  | .split _ _ _ t0 t1 => graphLeaves t0 + graphLeaves t1
  | .ranges t _ => graphLeaves t

/-- The query and the tree of a certificate, checked for sense (`pre` may refuse an operation). -/
def readGraphQuery (c : GraphProofLit) (pre : Nat → String → Except String Unit) :
    Except String (GraphProof.Query × GraphProof.Tree) := do
  let n := c.inputLow.size
  unless 0 < n do throw "inputLow: at least one input"
  unless 0 < c.nodes.size do throw "nodes: at least one operation"
  checkVector "inputLow" c.inputLow n
  checkVector "inputHigh" c.inputHigh n
  let mut sizes : Array Nat := #[n]
  let mut ops : Array GOp := #[]
  for o in c.nodes, k in [0:c.nodes.size] do
    pre k o.op
    let (op, m) ← readOp k o sizes
    ops := ops.push op
    sizes := sizes.push m
  let width := sizes.back!
  let first ← match c.objective, c.bound with
    | some a, some d =>
      checkVector "objective" a width
      checkVector "bound" #[d] 1
      pure [(ratList a, d.toRat)]
    | none, none => pure []
    | _, _ => throw "objective, bound: give both or neither"
  let mut more : List (List Rat × Rat) := []
  let cls := c.claims.getD #[]
  for cl in cls.reverse, r in [0:cls.size] do
    let i := cls.size - 1 - r
    checkVector s!"claims[{i}].objective" cl.objective width
    checkVector s!"claims[{i}].bound" #[cl.bound] 1
    more := (ratList cl.objective, cl.bound.toRat) :: more
  let any ← reluAny n width (c.anyOf.getD #[])
  let claims := first ++ more
  match c.anyOf with
  | none => if claims.isEmpty then throw "objective: give objective and bound, claims, or anyOf"
  | some a =>
    if a.isEmpty then throw "anyOf: at least one claim (none could hold)"
    unless claims.isEmpty do
      throw "anyOf: it replaces objective, bound and claims; give one or the other"
  for a in ratList c.inputLow, b in ratList c.inputHigh, j in [0:n] do
    unless decide (a ≤ b) do throw s!"inputHigh[{j}]: {showShort b} is below inputLow[{j}]"
  let Q : GraphProof.Query :=
    ⟨ops, (ratList c.inputLow).toArray, (ratList c.inputHigh).toArray, claims, any⟩
  let nc := if any.isEmpty then claims.length else 1
  let (t, k) ← graphTree c.proof sizes nc any.length (c.proof.size + 1) 0
  unless k = c.proof.size do throw s!"proof: {c.proof.size - k} steps after the end of the tree"
  return (Q, t)

/-- Say why a proof fails: the first leaf that leaves room. -/
def graphProofWhy (ar : GraphProof.Arith) (Q : GraphProof.Query) (t : GraphProof.Tree) :
    Except String Unit := do
  unless GraphProof.wellFormed Q.ops do
    throw "nodes: an operation reads a node that is not before it"
  let tab := GraphProof.tabOf Q.ops
  let some s := GraphProof.forward ar Q.ops tab Q.lo Q.hi Q.ops.size
    | throw "nodes: an operation failed its conditions (the reciprocal of an interval that \
        holds 0?)"
  let nc := if Q.any.isEmpty then Q.claims.length else 1
  for o in GraphProof.obls ar Q tab s t, w in graphWhere nc [] t do
    unless GraphProof.oblOk Q tab o do
      if o.leaf.weights.any (fun x => decide (x < 0)) then
        throw s!"{w}: weights must be at least 0"
      let low := match o.claim with
        | some k =>
          let cd := Q.claims.getD k ([], 0)
          GraphProof.claimLow Q tab o.st o.leaf cd.1 cd.2
        | none => GraphProof.anyLow Q tab o.st o.leaf
      throw (notProved s!"{w}: the backward bound leaves room for {showShort low}, which must be \
        at least 0{if Q.any.isEmpty then "" else " (above 0 unless a claim is not strict)"}; split \
        more or give better slopes")

/-- Validate a raw `net-graph-proof` certificate. -/
def verifyGraphProof (c : GraphProofLit) : Except String VerifiedGraphProof := do
  unless c.kind = "net-graph-proof" do
    throw s!"kind: expected \"net-graph-proof\", got \"{c.kind}\""
  let (Q, t) ← readGraphQuery c fun _ _ => pure ()
  if h : GraphProof.check Q t = true then
    return ⟨Q, t, h⟩
  else
    graphProofWhy GraphProof.exactA Q t
    throw "the check failed"

/-- `verifyGraphProof` of a certificate's JSON value. -/
def verifyGraphProofOfJson (j : Json) : Except String VerifiedGraphProof := do
  let cert ← fromJson? (α := GraphProofLit) j
  verifyGraphProof cert

/-- Parse a JSON string and `verifyGraphProof` it. -/
def verifyGraphProofJson (s : String) : Except String VerifiedGraphProof := do
  let j ← Json.parse s
  verifyGraphProofOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetGraphProof

open Englib.Run Englib.Cert

/-- Checks `net-graph-proof` certificates. -/
def checkGraphProof : KindCheck := .json fun j => do
  let V ← verifyGraphProofOfJson j
  let claim := if !V.Q.any.isEmpty then s!"at least one of the {V.Q.any.length} claims of anyOf"
    else if V.Q.claims.length = 1 then "the claim"
    else s!"each of the {V.Q.claims.length} claims"
  pure ("proved",
    s!"  (every input in the box gives an output that meets {claim}; {V.Q.ops.size} operations, \
      {graphLeaves V.t} leaves; ",
    ["the network means its value over the real numbers: rounding in floating point is not \
        included",
      "the operations are those of the deployed network (the checker trusts them)",
      "whether the network is an accurate model is a validation question",
      "the input box covers the inputs the network will see"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "net-graph-proof", check := checkGraphProof,
    help := "  kind = net-graph-proof: linear claims on the outputs of a network graph\n" ++
      "    (convolutions, residual connections, pooling), at every input of a box\n" }]

end Englib.Cert.Kinds.CoreNeuralNetGraphProof
