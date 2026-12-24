/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.NeuralNet.Defs

/-!
# Neural network output bounds certificates (JSON)

A `relu-bounds` certificate claims that a feed-forward ReLU network (`Englib.Core.NeuralNet`)
maps every input of a box into a box of outputs. The checker propagates intervals through the
network, on each cell of an optional uniform split of the input box, and compares with the claim.
With `training` (the training inputs), it also refuses an input box that goes outside their
range, coordinate by coordinate.

```json
{ "kind": "relu-bounds",
  "layers": [ { "weights": [[...], ...], "bias": [...] }, ... ],
  "inputLow": [...], "inputHigh": [...], "splits": [4, 4],
  "outputLow": [...], "outputHigh": [...], "name": "lift surrogate v3" }
```

## Main definitions

* `Cert.ReluBoundsLit`, `Cert.VerifiedReluBounds`, `Cert.verifyReluBoundsJson`.
* `Cert.TrainingCovers`: the input box lies within the range of the training inputs.

## Main statements

* `Cert.VerifiedReluBounds.mem` (in `Englib.Cert.Core.NeuralNet.Meaning`): **every input in the box
  gives outputs within the claimed
  bounds**, for the network in exact arithmetic.

## Tags

certificate, JSON, neural network, ReLU, interval bound propagation, surrogate model
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet

/-- One affine layer in JSON. -/
structure NetLayerLit where
  /-- Weights, one row per output. -/
  weights : Array (Array RatLit)
  /-- Biases, one per output. -/
  bias : Array RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `relu-bounds` certificate. -/
structure ReluBoundsLit where
  /-- Must be `"relu-bounds"`. -/
  kind : String
  /-- The layers, input first; ReLU between layers, none after the last. -/
  layers : Array NetLayerLit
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

/-- The input box `[l, u]` lies within the range of the training inputs, one coordinate at a
time: for each input `j`, some training input is at most `l[j]` and some is at least `u[j]`. -/
def TrainingCovers (train : List (List Rat)) (l u : List Rat) : Prop :=
  ∀ j < l.length, (∃ t ∈ train, (t[j]?.any fun v => decide (v ≤ l.getD j 0)) = true) ∧
    ∃ t ∈ train, (t[j]?.any fun v => decide (u.getD j 0 ≤ v)) = true

instance (train : List (List Rat)) (l u : List Rat) : Decidable (TrainingCovers train l u) := by
  unfold TrainingCovers; infer_instance

/-- The check: one positive split per input, and the propagated box of every cell inside the
claimed one. -/
def ReluBoundsCheck (net : List Layer) (l u : List Rat) (ks : List Nat) (A B : List Rat) : Prop :=
  ks.length = l.length ∧ (∀ k ∈ ks, 0 < k) ∧
    ∀ c ∈ cells l u ks, Within (bounds net c.1 c.2).1 (bounds net c.1 c.2).2 A B

instance (net : List Layer) (l u : List Rat) (ks : List Nat) (A B : List Rat) :
    Decidable (ReluBoundsCheck net l u ks A B) := by
  unfold ReluBoundsCheck; infer_instance

/-- A verified `relu-bounds` certificate. -/
structure VerifiedReluBounds where
  /-- The network. -/
  net : List Layer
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
  ok : ReluBoundsCheck net l u ks A B

/-- The rationals of a JSON vector. -/
def ratList (a : Array RatLit) : List Rat := a.toList.map RatLit.toRat

/-- The checked parts of a network certificate: the network, the input box, the splits, the
claimed output box, whether the training range was checked, and the number of outputs. -/
structure ReluInputs where
  /-- The network. -/
  net : List Layer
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
  /-- The number of outputs. -/
  width : Nat

/-- Check the shapes of a network certificate (any kind) and read it. -/
def reluInputs (cert : ReluBoundsLit) : Except String ReluInputs := do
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
  checkVector "outputLow" cert.outputLow width
  checkVector "outputHigh" cert.outputHigh width
  let l := ratList cert.inputLow
  let u := ratList cert.inputHigh
  for a in l, b in u, j in [0:n] do
    unless decide (a ≤ b) do throw s!"inputHigh[{j}]: {showShort b} is below inputLow[{j}]"
  let ks := (cert.splits.getD (Array.replicate n 1)).toList
  unless ks.length = n do throw s!"splits: {ks.length} values for {n} inputs"
  unless ks.all (0 < ·) do throw "splits: every value must be at least 1"
  let trained ← match cert.training with
    | none => pure false
    | some t => do
      let train := t.toList.map ratList
      unless decide (TrainingCovers train l u) do
        throw "inputLow, inputHigh: the box goes outside the range of the training inputs \
          (a network is not validated there)"
      pure true
  let net : List Layer := cert.layers.toList.map fun L =>
    { W := L.weights.toList.map ratList, b := ratList L.bias }
  pure ⟨net, l, u, ks, ratList cert.outputLow, ratList cert.outputHigh, trained, width⟩

/-- Validate a raw `relu-bounds` certificate. -/
def verifyReluBounds (cert : ReluBoundsLit) : Except String VerifiedReluBounds := do
  unless cert.kind = "relu-bounds" do
    throw s!"kind: expected \"relu-bounds\", got \"{cert.kind}\""
  let ⟨net, l, u, ks, A, B, trained, width⟩ ← reluInputs cert
  if hok : ReluBoundsCheck net l u ks A B then
    pure ⟨net, l, u, ks, A, B, trained, hok⟩
  else
    for c in cells l u ks do
      let (lo, hi) := bounds net c.1 c.2
      for a in lo, b in hi, alo in A, bhi in B, j in [0:width] do
        unless decide (alo ≤ a) do
          throw s!"outputLow[{j}]: the propagated bound {showShort a} on the cell from \
            {c.1.map showShort} to {c.2.map showShort} is below the claimed {showShort alo}; \
            a finer split (splits) may tighten it"
        unless decide (b ≤ bhi) do
          throw s!"outputHigh[{j}]: the propagated bound {showShort b} on the cell from \
            {c.1.map showShort} to {c.2.map showShort} is above the claimed {showShort bhi}; \
            a finer split (splits) may tighten it"
    throw "internal: bounds"

/-- `verifyReluBounds` of a certificate's JSON value. -/
def verifyReluBoundsOfJson (j : Json) : Except String VerifiedReluBounds := do
  let cert ← fromJson? (α := ReluBoundsLit) j
  verifyReluBounds cert

/-- Parse a JSON string and `verifyReluBounds` it. -/
def verifyReluBoundsJson (s : String) : Except String VerifiedReluBounds := do
  let j ← Json.parse s
  verifyReluBoundsOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNet

open Englib.Run Englib.Cert

/-- Checks `relu-bounds` certificates. -/
def checkReluBounds : KindCheck := .json fun j => do
  let V ← verifyReluBoundsOfJson j
  let train := if V.trained then "inside the range of the training inputs"
    else "training range not given"
  pure ("bounded",
    s!"  ({V.net.length} layers, {(Englib.NeuralNet.cells V.l V.u V.ks).length} cells, {train}; ",
    ["the network in exact arithmetic: floating-point inference rounds and needs a margin",
      "the weights are those of the deployed network (the checker trusts them)",
      "whether the network is an accurate model is a validation question"] ++
    (if V.trained then [] else ["inputs like those of the training (give `training`)"]))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "relu-bounds", check := checkReluBounds }]

end Englib.Cert.Kinds.CoreNeuralNet
