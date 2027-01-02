/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.NeuralNet.Training.Map
public import Init.Data.Dyadic

/-!
# Training step certificates (JSON)

A `training-step` certificate: the `layers` of a ReLU network before one step of training, a batch
(`inputs`, `targets`), the learning `rate`, and `newLayers`, the network after the step. The loss
is the mean over the batch of `½ Σ (output − target)²`. Optional: `momentum` with the `velocity`
before and `newVelocity` after, and `weightDecay`. The checker recomputes the step in exact
arithmetic; every stored number must be within `tolerance` of it.

```json
{ "kind": "training-step",
  "layers": [ { "weights": [[1]], "bias": [0] } ],
  "inputs": [[2]], "targets": [[0]], "rate": "1/10",
  "newLayers": [ { "weights": [["3/5"]], "bias": ["-1/5"] } ],
  "tolerance": 0 }
```

## Main definitions

* `Cert.TrainingStepLit`, `Cert.VerifiedTrainingStep`, `Cert.verifyTrainingStepJson`.

## Main statements

In `Englib.Cert.Core.NeuralNetTraining.Meaning`:

* `Cert.VerifiedTrainingStep.derivative`: **the gradient used is the derivative of the mean loss**.
* `Cert.VerifiedTrainingStep.weights_near`: **every new weight is within `tolerance` of the step**.

## Tags

certificate, JSON, neural network, training, backpropagation, gradient descent
-/

@[expose] public section

open Englib.Run Englib.Training

namespace Englib.Cert

/-- One layer: a row of weights for each neuron, and the biases. -/
structure TrainLayerLit where
  /-- The weights, one row per neuron. -/
  weights : Array (Array RatLit)
  /-- The biases. -/
  bias : Array RatLit
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure TrainingStepLit where
  /-- Must be `"training-step"`. -/
  kind : String
  /-- The network before the step. -/
  layers : Array TrainLayerLit
  /-- The inputs of the batch. -/
  inputs : Array (Array RatLit)
  /-- The targets of the batch. -/
  targets : Array (Array RatLit)
  /-- The learning rate. -/
  rate : RatLit
  /-- The network after the step. -/
  newLayers : Array TrainLayerLit
  /-- The largest difference allowed in any number. -/
  tolerance : RatLit
  /-- Momentum (default 0). -/
  momentum : Option RatLit := none
  /-- The velocity before the step (default 0). -/
  velocity : Option (Array TrainLayerLit) := none
  /-- The velocity after the step. -/
  newVelocity : Option (Array TrainLayerLit) := none
  /-- Weight decay (default 0). -/
  weightDecay : Option RatLit := none
  deriving FromJson, ToJson

/-- The largest number of weights and biases times examples. -/
def maxTrainingWork : Nat := 2000000

/-- A number of a certificate, with a nonzero denominator. -/
def trainRat (what : String) (q : RatLit) : Except String Rat := do
  if q.den == 0 then throw s!"{what}: zero denominator"
  pure q.toRat

/-- A network of a certificate. -/
def trainNet (what : String) (ls : Array TrainLayerLit) : Except String (Net Rat) :=
  ls.toList.mapM fun l => do
    unless l.weights.size == l.bias.size do
      throw s!"{what}: one row of weights and one bias for each neuron"
    if l.bias.isEmpty then throw s!"{what}: a layer without neurons"
    (List.range l.bias.size).mapM fun i => do
      let w ← (l.weights.getD i #[]).toList.mapM (trainRat what)
      let b ← trainRat what (l.bias.getD i default)
      pure (w, b)

/-- The number of weights and biases. -/
def netSize (net : Net Rat) : Nat :=
  net.foldl (fun n L => L.foldl (fun n r => n + r.1.length + 1) n) 0

/-- Which number of the stored network differs from the exact step, for the refusal. -/
def trainingMiss (tol : Rat) (stored exact : Net Rat) : String :=
  let bad := (List.range exact.length).flatMap fun l =>
    let s := stored.getD l []
    let e := exact.getD l []
    (List.range e.length).filterMap fun i =>
      let a := s.getD i ([], 0)
      let b := e.getD i ([], 0)
      if all2 (near tol) a.1 b.1 && near tol a.2 b.2 then none else some (l, i)
  match bad with
  | (l, i) :: _ => s!"newLayers: neuron {i} of layer {l} differs from the exact step by more than \
      the tolerance ({bad.length} neurons do)"
  | [] => "newLayers: not the shape of the network"

/-- The zero of the binary fractions, for backpropagation on them. -/
instance instZeroDyadicTraining : Zero Dyadic := ⟨.zero⟩

/-- A fraction whose denominator is a power of two as a binary fraction. -/
def toBinary (q : Rat) : Dyadic := Dyadic.ofIntWithPrec q.num q.den.log2

theorem keeps_toRat : Keeps Dyadic.toRat where
  zero := rfl
  add := Dyadic.toRat_add
  sub := Dyadic.toRat_sub
  mul := Dyadic.toRat_mul
  pos a := by
    change Dyadic.zero.toRat < a.toRat ↔ Dyadic.zero < a
    exact Dyadic.toRat_lt_toRat_iff

/-- The summed derivatives. When every number of the network and of the batch is a binary
fraction, as those of a training run are, they are computed on binary fractions, whose sums need
no common divisor. -/
def fastGradSum (net : Net Rat) (batch : List (List Rat × List Rat)) :
    { g : Net Rat // g = gradSum net batch } :=
  let dnet := mapNet toBinary net
  let dbatch := batch.map fun e => (e.1.map toBinary, e.2.map toBinary)
  if h : mapNet Dyadic.toRat dnet = net ∧
      (dbatch.map fun e => (e.1.map Dyadic.toRat, e.2.map Dyadic.toRat)) = batch then
    ⟨mapNet Dyadic.toRat (gradSum dnet dbatch), by rw [gradSum_map keeps_toRat, h.1, h.2]⟩
  else ⟨gradSum net batch, rfl⟩

/-- A verified `training-step` certificate. -/
structure VerifiedTrainingStep where
  /-- The network before. -/
  net : Net Rat
  /-- The examples. -/
  batch : List (List Rat × List Rat)
  /-- Learning rate. -/
  rate : Rat
  /-- Momentum. -/
  momentum : Rat
  /-- Weight decay. -/
  decay : Rat
  /-- Velocity before. -/
  velocity : Net Rat
  /-- The network after, as stored. -/
  stored : Net Rat
  /-- Tolerance. -/
  tol : Rat
  /-- Number of places where a hidden neuron computes exactly 0. -/
  zeros : Nat
  /-- **Proof**: every example has one value for each input of the network. -/
  shape : (batch.all fun e => shaped e.1.length net) = true
  /-- **Proof**: the network has a layer. -/
  nonempty : net ≠ []
  /-- **Proof**: there is an example. -/
  batchNonempty : batch ≠ []
  /-- **Proof**: no hidden neuron computes 0, if `zeros` says so. -/
  counted : zeros = (batch.map fun e => kinks net e.1).sum
  /-- **Proof**: the stored network is the exact step, within the tolerance. -/
  near : nearNet tol stored (weightsNext rate net
    (velocityNext momentum decay batch.length velocity (gradSum net batch) net)) = true

/-- Validate a raw `training-step` certificate. -/
def verifyTrainingStep (c : TrainingStepLit) : Except String VerifiedTrainingStep := do
  unless c.kind = "training-step" do
    throw s!"kind: expected \"training-step\", got \"{c.kind}\""
  let net ← trainNet "layers" c.layers
  let stored ← trainNet "newLayers" c.newLayers
  unless c.inputs.size == c.targets.size do throw "inputs, targets: one target for each input"
  if maxTrainingWork < netSize net * c.inputs.size then
    throw s!"layers, inputs: more than {maxTrainingWork} weights times examples"
  let batch ← (List.range c.inputs.size).mapM fun i => do
    let x ← (c.inputs.getD i #[]).toList.mapM (trainRat "inputs")
    let t ← (c.targets.getD i #[]).toList.mapM (trainRat "targets")
    pure (x, t)
  let outputs := (net.getLast?.map List.length).getD 0
  unless batch.all fun e => e.2.length == outputs do
    throw s!"targets: each needs {outputs} values, one for each output"
  let rate ← trainRat "rate" c.rate
  let tol ← trainRat "tolerance" c.tolerance
  let momentum ← (c.momentum.mapM (trainRat "momentum")).map (·.getD 0)
  let decay ← (c.weightDecay.mapM (trainRat "weightDecay")).map (·.getD 0)
  let velocity ← match c.velocity with
    | none => pure (zeroNet net)
    | some v => do
      let v ← trainNet "velocity" v
      unless nearNet 0 (zeroNet v) (zeroNet net) do throw "velocity: not the shape of the network"
      pure v
  if hs : (batch.all fun e => shaped e.1.length net) = true then
    if hn : net ≠ [] then
      if hb : batch ≠ [] then
        let ⟨g, hg⟩ := fastGradSum net batch
        let next := velocityNext momentum decay batch.length velocity g net
        let weights := weightsNext rate net next
        if let some v := c.newVelocity then
          unless nearNet tol (← trainNet "newVelocity" v) next do
            throw "newVelocity: differs from the exact velocity by more than the tolerance"
        if h : nearNet tol stored weights = true then
          pure { net, batch, rate, momentum, decay, velocity, stored, tol
                 zeros := (batch.map fun e => kinks net e.1).sum
                 shape := hs, nonempty := hn, batchNonempty := hb, counted := rfl, near := hg ▸ h }
        else throw (trainingMiss tol stored weights)
      else throw "inputs: give at least one example"
    else throw "layers: give at least one"
  else throw "layers: every neuron needs one weight for each output of the layer before, and every \
    input one value for each weight of the first layer"

/-- `verifyTrainingStep` of a certificate's JSON value. -/
def verifyTrainingStepOfJson (j : Json) : Except String VerifiedTrainingStep := do
  verifyTrainingStep (← fromJson? (α := TrainingStepLit) j)

/-- Parse a JSON string and `verifyTrainingStep` it. -/
def verifyTrainingStepJson (s : String) : Except String VerifiedTrainingStep := do
  let j ← Json.parse s
  verifyTrainingStepOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetTraining

open Englib.Run Englib.Cert

/-- Checks `training-step` certificates. -/
def checkTrainingStep : KindCheck := .json fun j => do
  let V ← verifyTrainingStepOfJson j
  pure ("step-verified",
    s!"  (every new weight is within {showShort V.tol} of the gradient step on \
      {V.batch.length} examples; ",
    ["the batch and the rate are those the training used"] ++
      (if V.zeros == 0 then [] else
        [s!"at {V.zeros} places a neuron computes exactly 0, where the derivative 0 is taken"]))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "training-step", check := checkTrainingStep }]

end Englib.Cert.Kinds.CoreNeuralNetTraining
