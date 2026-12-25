/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNet
public import Englib.Core.NeuralNet.Equiv.Defs

/-!
# Certificates: equivalence of two ReLU networks over a box (JSON)

A `relu-equivalence` certificate gives two feed-forward ReLU networks of the same shape, an input
box (with optional splits) and a claimed gap per output:

```json
{ "kind": "relu-equivalence",
  "layers":  [ { "weights": [[...], ...], "bias": [...], "scale": [...], "shift": [...] }, ... ],
  "layers2": [ { "weights": [[...], ...], "bias": [...] }, ... ],
  "inputLow": [...], "inputHigh": [...], "splits": [4, 4],
  "gap": [...] }
```

It claims that for every input `x` of the box, the outputs `y1` of the first network (`layers`)
and `y2` of the second (`layers2`), both in exact arithmetic, satisfy `|y2_k − y1_k| ≤ gap[k]`
for every output `k` (`Englib.Core.NeuralNet.Equiv`). A layer of the first network may have an
affine map per output after its dense map, `scale ⊙ (W x + b) + shift` (a batch normalisation at
inference; both optional), applied before ReLU. The checker fuses these maps into the dense
layers in exact arithmetic (`NeuralNet.PLayer.fuse`) and propagates, on each cell of the split
box, the boxes of the two networks and the bound on their difference (`NeuralNet.gapsE`).

## Main definitions

* `Cert.VerifiedReluEquivalence`, `Cert.verifyReluEquivalenceJson`.

## Main statements

* `Cert.VerifiedReluEquivalence.near` (in `Englib.Cert.Core.NeuralNetEquiv.Meaning`): **every
  input in the box gives outputs of the two networks within the claimed gaps of each other**.

## Tags

certificate, JSON, neural network, ReLU, equivalence, pruning, batch normalisation, fusion
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet

/-- One layer of the first network in JSON: a dense map and an optional affine map per output. -/
structure EquivLayerLit where
  /-- Weights, one row per output. -/
  weights : Array (Array RatLit)
  /-- Biases, one per output. -/
  bias : Array RatLit
  /-- The factor of each output, applied after the dense map (default: none). -/
  scale : Option (Array RatLit) := none
  /-- The number added to each output after the scaling (default: none). -/
  shift : Option (Array RatLit) := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `relu-equivalence` certificate. -/
structure ReluEquivalenceLit where
  /-- Must be `"relu-equivalence"`. -/
  kind : String
  /-- The layers of the first network, input first; ReLU between layers (after the affine map
  per output, if any), none after the last. -/
  layers : Array EquivLayerLit
  /-- The layers of the second network, of the same sizes as those of the first. They are
  dense layers: `scale` and `shift` are read only so that a certificate giving them here is
  refused, not accepted with these fields ignored. -/
  layers2 : Array EquivLayerLit
  /-- Lower ends of the input box. -/
  inputLow : Array RatLit
  /-- Upper ends of the input box. -/
  inputHigh : Array RatLit
  /-- Number of equal parts along each input (default 1). -/
  splits : Option (Array Nat) := none
  /-- Claimed bound on `|y2_k − y1_k|` for each output `k`: the second network against the
  first, same input. -/
  gap : Array RatLit
  /-- Training inputs: if given, the input box must lie within their range. -/
  training : Option (Array (Array RatLit)) := none
  /-- Name of the pair of networks (for the report). -/
  name : Option String := none
  deriving FromJson, ToJson, Repr

/-- The `relu-bounds` fields of a certificate for the given dense layers, with placeholder output
bounds (`0`, one per output) so that `reluInputs` checks the shapes of the network and of the
input box. -/
def ReluEquivalenceLit.toBounds (c : ReluEquivalenceLit) (layers : Array NetLayerLit) :
    ReluBoundsLit :=
  let width := match layers.back? with
    | some L => L.weights.size
    | none => c.inputLow.size
  let z : Array RatLit := Array.replicate width ⟨0, 1⟩
  { kind := c.kind, layers := layers, inputLow := c.inputLow, inputHigh := c.inputHigh,
    splits := c.splits, outputLow := z, outputHigh := z, training := c.training,
    name := c.name }

/-- The dense part of the layers in JSON, without their affine maps per output. -/
def denseLits (layers : Array EquivLayerLit) : Array NetLayerLit :=
  layers.map fun L => ⟨L.weights, L.bias⟩

/-- The check: one positive split per input, and on every cell, the two networks (the first
with its affine maps per output fused into its dense layers) have the same shape and the
propagated bounds on their difference (`gapsE`, both networks reading the same inputs) are at
most the claimed ones `G`. -/
def ReluEquivalenceCheck (net1 : List PLayer) (net2 : List Layer) (l u : List Rat)
    (ks : List Nat) (G : List Rat) : Prop :=
  ks.length = l.length ∧ (∀ k ∈ ks, 0 < k) ∧
    ∀ c ∈ cells l u ks,
      (gapsE (net1.map PLayer.fuse) net2 c.1 c.2 c.1 c.2 (zeros c.1)).1 = true ∧
      leAll (gapsE (net1.map PLayer.fuse) net2 c.1 c.2 c.1 c.2 (zeros c.1)).2 G = true

instance (net1 : List PLayer) (net2 : List Layer) (l u : List Rat) (ks : List Nat)
    (G : List Rat) : Decidable (ReluEquivalenceCheck net1 net2 l u ks G) := by
  unfold ReluEquivalenceCheck; infer_instance

/-- A verified `relu-equivalence` certificate. -/
structure VerifiedReluEquivalence where
  /-- The first network, with its affine maps per output. -/
  net1 : List PLayer
  /-- The second network. -/
  net2 : List Layer
  /-- Input box, lower ends. -/
  l : List Rat
  /-- Input box, upper ends. -/
  u : List Rat
  /-- Splits. -/
  ks : List Nat
  /-- The claimed gaps. -/
  G : List Rat
  /-- Whether the training range was checked. -/
  trained : Bool
  /-- **Proof** of the check. -/
  ok : ReluEquivalenceCheck net1 net2 l u ks G

/-- Say why a cell fails: the first gap too small (the steps of `gapsE`). -/
def reluEquivalenceWhy (net1 net2 : List Layer) (c : List Rat × List Rat) (G : List Rat) :
    Except String Unit := do
  let cell := s!"the cell from {c.1.map showShort} to {c.2.map showShort}"
  let mut l1 := c.1
  let mut u1 := c.2
  let mut l2 := c.1
  let mut u2 := c.2
  let mut e := zeros c.1
  for L1 in net1, L2 in net2, i in [0:net1.length] do
    unless sameRows L1.W L1.b L2.W L2.b do
      throw s!"layers2[{i}]: not the shape of layers[{i}]"
    let g := layerDiff L1 L2 l1 u1 l2 u2 e
    if i + 1 = net1.length then
      for a in g, b in G, j in [0:g.length] do
        unless decide (a ≤ b) do
          throw s!"gap[{j}]: the propagated bound {showShort a} on the difference of the two \
            networks on {cell} is above the claimed {showShort b}; a finer split (splits) may \
            tighten it"
    let h1 := affHi L1 l1 u1
    let h2 := affHi L2 l2 u2
    e := reluGapT h1 h2 g
    l1 := relu (affLo L1 l1 u1)
    l2 := relu (affLo L2 l2 u2)
    u1 := relu h1
    u2 := relu h2

/-- Validate a raw `relu-equivalence` certificate. -/
def verifyReluEquivalence (c : ReluEquivalenceLit) : Except String VerifiedReluEquivalence := do
  unless c.kind = "relu-equivalence" do
    throw s!"kind: expected \"relu-equivalence\", got \"{c.kind}\""
  let I ← reluInputs (c.toBounds (denseLits c.layers))
  unless c.layers2.size = c.layers.size do
    throw s!"layers2: {c.layers2.size} layers for the {c.layers.size} of layers (the two \
      networks must have the same shape)"
  for L in c.layers, M in c.layers2, i in [0:c.layers.size] do
    if let some s := L.scale then checkVector s!"layers[{i}].scale" s L.weights.size
    if let some t := L.shift then checkVector s!"layers[{i}].shift" t L.weights.size
    if M.scale.isSome || M.shift.isSome then
      throw s!"layers2[{i}]: scale and shift are read on the first network only (layers); \
        give the second network with its affine maps per output fused into its weights and \
        biases"
    unless M.weights.size = L.weights.size do
      throw s!"layers2[{i}].weights: {M.weights.size} rows for the {L.weights.size} of \
        layers[{i}] (the two networks must have the same shape)"
  let I2 ← match reluInputs (c.toBounds (denseLits c.layers2)) with
    | .ok I2 => pure I2
    | .error e => throw (e.replace "layers" "layers2")
  checkVector "gap" c.gap I.width
  let G := ratList c.gap
  let net1 : List PLayer := c.layers.toList.map fun L =>
    { W := L.weights.toList.map ratList, b := ratList L.bias, scale := L.scale.map ratList,
      shift := L.shift.map ratList }
  if hok : ReluEquivalenceCheck net1 I2.net I.l I.u I.ks G then
    pure ⟨net1, I2.net, I.l, I.u, I.ks, G, I.trained, hok⟩
  else
    for cell in cells I.l I.u I.ks do
      reluEquivalenceWhy (net1.map PLayer.fuse) I2.net cell G
    throw "internal: gaps"

/-- `verifyReluEquivalence` of a certificate's JSON value. -/
def verifyReluEquivalenceOfJson (j : Json) : Except String VerifiedReluEquivalence := do
  let cert ← fromJson? (α := ReluEquivalenceLit) j
  verifyReluEquivalence cert

/-- Parse a JSON string and `verifyReluEquivalence` it. -/
def verifyReluEquivalenceJson (s : String) : Except String VerifiedReluEquivalence := do
  let j ← Json.parse s
  verifyReluEquivalenceOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetEquiv

open Englib.Run Englib.Cert

/-- Checks `relu-equivalence` certificates. -/
def checkReluEquivalence : KindCheck := .json fun j => do
  let V ← verifyReluEquivalenceOfJson j
  let train := if V.trained then "inside the range of the training inputs"
    else "training range not given"
  let maps := (V.net1.filter fun L => L.scale.isSome || L.shift.isSome).length
  let fused := if maps = 0 then "" else
    s!"{maps} affine maps per output of the first network fused exactly; "
  let same := if V.G.all (· == 0) then "the two networks give the same outputs; " else ""
  pure ("bounded",
    s!"  (two networks at the same input, both in exact arithmetic; {same}{fused}\
      {V.net2.length} layers, {(Englib.NeuralNet.cells V.l V.u V.ks).length} cells, {train}; ",
    ["both networks in exact arithmetic: floating-point inference rounds and needs a margin \
        (relu-float-gap bounds it)",
      "the weights of each network are those of the network it stands for (the checker trusts \
        them)",
      "whether either network is an accurate model is a validation question"] ++
    (if V.trained then [] else ["inputs like those of the training (give `training`)"]))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "relu-equivalence", check := checkReluEquivalence,
    help := "  kind = relu-equivalence: two ReLU networks of the same shape (pruned, rounded,\n" ++
      "    fused) give outputs within the claimed gaps of each other, at every input of a box\n" }]

end Englib.Cert.Kinds.CoreNeuralNetEquiv
