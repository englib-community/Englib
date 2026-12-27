/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetGraphProof
public import Englib.Cert.Core.NeuralNetIntGraph
public import Englib.Core.NeuralNet.QuantGapGraph.Defs

/-!
# Certificates: the gap between an integer network with convolutions and its original (JSON)

A `quantized-net-gap` certificate with `nodes` has an integer network graph, the `nodes` of a
`quantized-graph-proof` certificate, and the network with real weights that it was made from, the
operations of `net-graph-bounds` (`Englib.Core.NeuralNet.QuantGapGraph`):

```json
{ "kind": "quantized-net-gap",
  "inputScale": "1/255", "inputZero": -128, "inputMin": -128, "inputMax": 127,
  "nodes": [ { "op": "conv2d", ... }, { "op": "requantize", ... }, { "op": "clamp", ... }, ... ],
  "reference": [ { "op": "conv2d", ... }, { "op": "relu" }, ... ],
  "tensors": [ { "reference": 2, "node": 3, "scale": "3/1000", "zero": -128 }, ... ],
  "inputLow": [...], "inputHigh": [...],
  "gap": [0.26, 0.31],
  "margins": [ { "class": 0, "other": 1, "bound": 0.4 } ] }
```

`tensors` say which nodes of the two networks are the same tensor, with its scale and zero point:
node `reference` of the original is near `scale · (q − zero)`, with `q` the integers of node `node`.
The last one is the output of both.

It claims that for every real input `x` of the box, and the integers `q` that `x` is quantised to
(`QuantGapGraph.Quantised`), each output of the integer network, as a real number, is within
`gap[k]` of that of the original, and that from the original to the integer network `other` gains at
most `bound` on `class`.

## Main definitions

* `Cert.VerifiedQuantGapGraph`, `Cert.verifyQuantGapGraph`.

## Main statements

* `Cert.VerifiedQuantGapGraph.near`, `same_class`, `fits` (in
  `Englib.Cert.Core.NeuralNetQuantGapGraph.Meaning`).

## Tags

certificate, JSON, neural network, quantisation, int8, convolution, reference network
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet
open Englib.NeuralNet.QuantGapGraph (Claim How Query gapClaims marginClaim)

/-- A tensor of both networks. -/
structure GapTensorLit where
  /-- The node of the original network (0 is the input). -/
  reference : Nat
  /-- The node of the integer network (0 is the input). -/
  node : Nat
  /-- The scale: the integer `q` stands for `scale · (q − zero)`. -/
  scale : RatLit
  /-- The zero point. -/
  zero : Int
  deriving FromJson, ToJson

/-- A claim on the difference of two outputs. -/
structure GapMarginLit where
  /-- An output. -/
  «class» : Nat
  /-- Another one. -/
  other : Nat
  /-- How much `other` may gain on `class` from the original to the integer network. -/
  bound : RatLit
  deriving FromJson, ToJson

/-- Raw (untrusted) `quantized-net-gap` certificate of an integer network graph. -/
structure QuantGapGraphLit where
  /-- Must be `"quantized-net-gap"`. -/
  kind : String
  /-- The scale of the input (greater than 0). -/
  inputScale : RatLit
  /-- The zero point of the input. -/
  inputZero : Int
  /-- The least quantised input. -/
  inputMin : Int
  /-- The greatest quantised input. -/
  inputMax : Int
  /-- How far the integer before the clamp may be from `inputZero + x / inputScale` (default 1/2:
  a rounding to nearest of the exact quotient). -/
  inputError : Option RatLit := none
  /-- The operations of the integer network, as in `quantized-graph-proof`. -/
  nodes : Array IntOpLit
  /-- The operations of the original network, as in `net-graph-bounds`. -/
  reference : Array GraphOpLit
  /-- The tensors that both networks compute, in order, the output last. -/
  tensors : Array GapTensorLit
  /-- Lower ends of the box of the real inputs. -/
  inputLow : Array RatLit
  /-- Upper ends of the box of the real inputs. -/
  inputHigh : Array RatLit
  /-- The claimed gap of each output. -/
  gap : Option (Array RatLit) := none
  /-- Claims on differences of outputs. -/
  margins : Option (Array GapMarginLit) := none
  /-- Integer inputs with the outputs that the runtime gave (optional). -/
  samples : Option (Array IntSampleLit) := none
  /-- A proof tree of the joint graph, in preorder, as in `net-graph-proof` (default: the ranges and
  one leaf). -/
  proof : Option (Array GraphStepLit) := none
  /-- A name for the network (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- A verified `quantized-net-gap` certificate of an integer network graph. -/
structure VerifiedQuantGapGraph where
  /-- The query. -/
  Q : Query
  /-- The plan of the joint graph. -/
  hows : List How
  /-- The nodes that are nearly the same. -/
  twins : List (Nat × Nat)
  /-- The proof tree. -/
  t : GraphProof.Tree
  /-- The gaps claimed (none: only margins). -/
  gap : List Rat
  /-- The margins claimed: a class, another one and the bound. -/
  margins : List (Nat × Nat × Rat)
  /-- The samples: integer inputs and recorded outputs. -/
  samples : List (Array Int × Array Int)
  /-- **Proof**: the check passes. -/
  ok : QuantGapGraph.check Q hows twins t = true
  /-- **Proof**: the claims are those of the gaps and of the margins. -/
  okClaims : Q.claims = gapClaims gap ++ margins.map fun m => marginClaim Q.n m.1 m.2.1 m.2.2
  /-- **Proof**: a gap for each output, or none; each margin is of outputs that exist; the scale of
  the output is above 0. -/
  okSizes : (gap = [] ∨ gap.length = Q.n) ∧ (∀ m ∈ margins, m.1 < Q.n ∧ m.2.1 < Q.n) ∧ 0 < Q.so
  /-- **Proof**: the integer network gives the recorded outputs. -/
  okSamples : samplesOk Q.ops samples = true

/-- The operations and the sizes of the nodes, read one after the other by `f`. -/
def gapNodes {α β : Type} (what : String) (f : Nat → α → Array Nat → Except String (β × Nat))
    (as : Array α) (n : Nat) : Except String (Array β × Array Nat) := do
  let mut sizes : Array Nat := #[n]
  let mut ops : Array β := #[]
  for a in as, k in [0:as.size] do
    let (op, m) ← (f k a sizes).mapError (what ++ ·)
    ops := ops.push op
    sizes := sizes.push m
  return (ops, sizes)

/-- The tensors, checked for sense. -/
def gapTensors (c : QuantGapGraphLit) (iszs rszs : Array Nat) :
    Except String (List QuantGapGraph.Plan.Tensor) := do
  let mut last := (0, 0)
  let mut out : List QuantGapGraph.Plan.Tensor := [⟨0, 0, c.inputScale.toRat, c.inputZero⟩]
  for T in c.tensors, i in [0:c.tensors.size] do
    let at_ := s!"tensors[{i}]"
    unless last.1 < T.reference ∧ last.2 < T.node do
      throw s!"{at_}: give the tensors in the order of the nodes, without the input"
    unless T.reference < rszs.size do throw s!"{at_}.reference: no node {T.reference}"
    unless T.node < iszs.size do throw s!"{at_}.node: no node {T.node}"
    unless rszs.getD T.reference 0 = iszs.getD T.node 0 do
      throw s!"{at_}: node {T.reference} of the reference has {rszs.getD T.reference 0} entries, \
        node {T.node} of the integer network {iszs.getD T.node 0}"
    checkVector s!"{at_}.scale" #[T.scale] 1
    unless 0 < T.scale.toRat do throw s!"{at_}.scale: must be greater than 0"
    last := (T.reference, T.node)
    out := ⟨T.reference, T.node, T.scale.toRat, T.zero⟩ :: out
  unless last.1 + 1 = rszs.size ∧ last.2 + 1 = iszs.size do
    throw "tensors: the last one must be the output of both networks, their last nodes"
  return out.reverse

/-- The tensor near the node of the plan that has no meaning, for the report. -/
def gapPlanWhy (E : QuantGapGraph.Env) : List How → Array QuantGapGraph.Link × Array GOp → String
  | [], _ => "tensors: the outputs do not have the scale of the last tensor"
  | h :: hs, r =>
    match E.make r.1 h with
    | some q => gapPlanWhy E hs (r.1.push q.1, r.2.push q.2)
    | none =>
      let near := match h with
        | .requant _ k _ _ | .add _ _ k | .pool _ k | .relu _ k => s!"nodes[{k - 1}]"
        | .lin _ i _ _ => s!"nodes[{i - 2}]"
        | .ref i _ _ => s!"reference[{i}]"
        | _ => "the outputs"
      s!"tensors: {near} does not fit the scales and the nodes given (a pooling keeps the scale and \
        the zero point of its input, and the two terms of a sum need the same scale)"

/-- Say why the check fails. -/
def gapGraphWhy (Q : Query) (hs : List How) (tw : List (Nat × Nat)) (nGap : Nat) : String :=
  match Q.env with
  | none => Id.run do
    for k in [0:Q.iops.size] do
      if let some bs := IntGraph.forward Q.iops Q.ibox.1 Q.ibox.2 k then
        if (IntGraph.forward Q.iops Q.ibox.1 Q.ibox.2 (k + 1)).isNone then
          return intStepWhy (k - 1) bs (Q.iops.getD k default)
    return "nodes: an operation reads a node or an entry that is not there"
  | some E =>
    match E.assemble hs (#[.ref 0], #[]) with
    | none => gapPlanWhy E hs (#[.ref 0], #[])
    | some (_, ops) =>
      match QuantGapGraph.lows (Q.joint ops) tw with
      | none => "nodes: an operation of the reference failed its conditions (the reciprocal of an \
          interval that holds 0?)"
      | some vs => Id.run do
        for v in vs, c in Q.claims, i in [0:vs.length] do
          if v < 0 then
            let what := if i < 2 * nGap then s!"gap[{i / 2}]" else s!"margins[{i - 2 * nGap}].bound"
            return notProved s!"{what}: the checker finds {showShort (c.d - v)}, above the claimed \
              {showShort c.d}"
        return "the proof does not prove the claims"

/-- Validate a raw `quantized-net-gap` certificate of an integer network graph. -/
def verifyQuantGapGraph (c : QuantGapGraphLit) : Except String VerifiedQuantGapGraph := do
  unless c.kind = "quantized-net-gap" do
    throw s!"kind: expected \"quantized-net-gap\", got \"{c.kind}\""
  let n := c.inputLow.size
  unless 0 < n do throw "inputLow: at least one input"
  checkVector "inputLow" c.inputLow n
  checkVector "inputHigh" c.inputHigh n
  for a in c.inputLow, b in c.inputHigh, j in [0:n] do
    unless a.toRat ≤ b.toRat do
      throw s!"inputHigh[{j}]: {showShort b.toRat} is below inputLow[{j}]"
  checkVector "inputScale" #[c.inputScale] 1
  let s := c.inputScale.toRat
  unless 0 < s do throw "inputScale: must be greater than 0"
  unless c.inputMin ≤ c.inputMax do throw "inputMax: below inputMin"
  let e0 := c.inputError.getD ⟨1, 2⟩
  checkVector "inputError" #[e0] 1
  unless 0 ≤ e0.toRat do throw "inputError: at least 0"
  unless 0 < c.nodes.size ∧ 0 < c.reference.size do
    throw "nodes, reference: at least one operation each"
  let (ops, iszs) ← gapNodes "" readIntOp c.nodes n
  let (ref, rszs) ← gapNodes "reference: " readOp c.reference n
  let Ts ← gapTensors c iszs rszs
  let width := iszs.back!
  let some T := c.tensors.back? | throw "tensors: at least the output"
  let G := ratList (c.gap.getD #[])
  if let some g := c.gap then checkVector "gap" g width
  let ms := c.margins.getD #[]
  for m in ms, i in [0:ms.size] do
    unless m.class < width ∧ m.other < width do throw s!"margins[{i}]: no such output"
    unless m.class ≠ m.other do throw s!"margins[{i}]: two different outputs expected"
    checkVector s!"margins[{i}].bound" #[m.bound] 1
  let M := ms.toList.map fun m => (m.class, m.other, m.bound.toRat)
  let claims := gapClaims G ++ M.map fun m => marginClaim width m.1 m.2.1 m.2.2
  if claims.isEmpty then throw "gap: give gap or margins"
  let ss := c.samples.getD #[]
  for s in ss, i in [0:ss.size] do
    intSize s!"samples[{i}].input" s.input n
    intSize s!"samples[{i}].output" s.output width
  let S := ss.toList.map fun s => (s.input, s.output)
  let Q : Query :=
    { ops, ref, s, z := c.inputZero, e := e0.toRat, qlo := c.inputMin, qhi := c.inputMax,
      so := T.scale.toRat, zo := T.zero, lo := c.inputLow.map RatLit.toRat,
      hi := c.inputHigh.map RatLit.toRat, n := width, claims }
  let some E := Q.env | throw (gapGraphWhy Q [] [] 0)
  let (hows, twins) ← QuantGapGraph.Plan.find E Ts
  let nc := claims.length
  let t : GraphProof.Tree ← match c.proof with
    | none => pure (.ranges (.leaf (List.replicate nc {})) #[])
    | some steps =>
      let some (_, jops) := E.assemble hows (#[.ref 0], #[]) | throw (gapGraphWhy Q hows twins 0)
      let (t, k) ← graphTree steps (QuantGapGraph.sizesOf jops n) nc 0 (steps.size + 1) 0
      unless k = steps.size do throw s!"proof: {steps.size - k} steps after the end of the tree"
      pure t
  if hs : samplesOk Q.ops S = true then
    if hz : (G = [] ∨ G.length = Q.n) ∧ (∀ m ∈ M, m.1 < Q.n ∧ m.2.1 < Q.n) ∧ 0 < Q.so then
      if h : QuantGapGraph.check Q hows twins t = true then
        return ⟨Q, hows, twins, t, G, M, S, h, rfl, hz, hs⟩
      else throw (gapGraphWhy Q hows twins G.length)
    else throw "gap, margins: the sizes do not fit"
  else throw "samples: the integer network gives other outputs than those recorded: the integers or \
    the law are not those of the runtime"

end Englib.Cert
