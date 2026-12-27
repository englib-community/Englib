/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetGraph
public import Englib.Core.NeuralNet.Slope.Defs

/-!
# Certificates: monotonicity and Lipschitz bounds of a network graph (JSON)

A `net-graph-slopes` certificate claims how the outputs of a network change over a box of
inputs:

```json
{ "kind": "net-graph-slopes",
  "nodes": [ { "op": "dense", ... }, { "op": "tanh" }, ... ],
  "inputLow": [...], "inputHigh": [...],
  "lipschitz": [["3/2", "1/4", ...], ...],
  "monotone": [ { "output": 0, "input": 2, "direction": "increasing" } ] }
```

The nodes are those of `net-graph-bounds` (`Cert.readOp`), `softmax` excepted. The checker
propagates boxes and slope intervals (`NeuralNet.outSlopes`) and checks:
* `lipschitz[k][j]`: at least the greatest absolute slope of output `k` with respect to input
  `j`, so `|f_k(y) − f_k(x)| ≤ Σ_j lipschitz[k][j] |y_j − x_j|` for any `x`, `y` in the box;
* `monotone`: the slopes of `output` with respect to `input` are all at least 0
  (`"increasing"`) or all at most 0 (`"decreasing"`).
At least one claim is needed.

## Main definitions

* `Cert.SlopesLit`, `Cert.VerifiedSlopes`, `Cert.verifySlopesJson`.

## Main statements

* `Cert.VerifiedSlopes.lipschitz` and `Cert.VerifiedSlopes.monotone` (in
  `Englib.Cert.Core.NeuralNetSlopes.Meaning`).

## Tags

certificate, JSON, neural network, monotonicity, Lipschitz constant
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet

/-- A claim of monotonicity in JSON. -/
structure MonoLit where
  /-- The output. -/
  output : Nat
  /-- The input. -/
  input : Nat
  /-- `"increasing"` or `"decreasing"`. -/
  direction : String
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `net-graph-slopes` certificate. -/
structure SlopesLit where
  /-- Must be `"net-graph-slopes"`. -/
  kind : String
  /-- The operations, in order (as in `net-graph-bounds`). -/
  nodes : Array GraphOpLit
  /-- Lower ends of the input box. -/
  inputLow : Array RatLit
  /-- Upper ends of the input box. -/
  inputHigh : Array RatLit
  /-- Claimed Lipschitz bounds, one row per output, one entry per input. -/
  lipschitz : Option (Array (Array RatLit)) := none
  /-- Claimed monotonicity. -/
  monotone : Option (Array MonoLit) := none
  /-- Training inputs: if given, the input box must lie within their range. -/
  training : Option (Array (Array RatLit)) := none
  /-- Name of the network (for the report). -/
  name : Option String := none
  deriving FromJson, ToJson, Repr

/-- Whether every claimed Lipschitz bound is at least the greatest absolute slope. -/
def slopeLipOk (S : Slopes) (n : Nat) (L : Array (Array Rat)) : Bool :=
  (List.range L.size).all fun k =>
    (List.range n).all fun j => decide (absSlope S k j ≤ at0 (rowOf L k) j)

/-- Whether each claim `(output, input, increasing)` of monotonicity holds of the slopes. -/
def slopeMonoOk (S : Slopes) (mono : List (Nat × Nat × Bool)) : Bool :=
  mono.all fun c =>
    if c.2.2 then decide (0 ≤ at0 (rowOf S.1 c.1) c.2.1)
    else decide (at0 (rowOf S.2 c.1) c.2.1 ≤ 0)

/-- The check: slopes computed, and every claim holds of them. -/
def SlopesCheck (ops : List GOp) (l u : Array Rat) (L : Array (Array Rat))
    (mono : List (Nat × Nat × Bool)) : Prop :=
  (outSlopes ops l u).1 = true ∧ slopeLipOk (outSlopes ops l u).2 l.size L = true ∧
    slopeMonoOk (outSlopes ops l u).2 mono = true

instance (ops : List GOp) (l u : Array Rat) (L : Array (Array Rat))
    (mono : List (Nat × Nat × Bool)) : Decidable (SlopesCheck ops l u L mono) := by
  unfold SlopesCheck; infer_instance

/-- A verified `net-graph-slopes` certificate. -/
structure VerifiedSlopes where
  /-- The operations. -/
  ops : List GOp
  /-- Input box, lower ends. -/
  l : Array Rat
  /-- Input box, upper ends. -/
  u : Array Rat
  /-- Claimed Lipschitz bounds (empty if none). -/
  L : Array (Array Rat)
  /-- Claimed monotonicity: `(output, input, increasing)`. -/
  mono : List (Nat × Nat × Bool)
  /-- Whether the training range was checked. -/
  trained : Bool
  /-- **Proof** of the check. -/
  ok : SlopesCheck ops l u L mono

/-- Say why the check fails. -/
def slopesWhy (S : Slopes) (n : Nat) (L : Array (Array Rat)) (mono : List (Nat × Nat × Bool)) :
    Except String Unit := do
  for k in [0:L.size] do
    for j in [0:n] do
      unless decide (absSlope S k j ≤ at0 (rowOf L k) j) do
        throw s!"lipschitz[{k}][{j}]: the slopes of output {k} with respect to input {j} \
          reach {showShort (absSlope S k j)} in magnitude, above the claimed \
          {showShort (at0 (rowOf L k) j)}"
  for (k, j, inc) in mono do
    let lo := at0 (rowOf S.1 k) j
    let hi := at0 (rowOf S.2 k) j
    unless (if inc then decide (0 ≤ lo) else decide (hi ≤ 0)) do
      throw s!"monotone: the slopes of output {k} with respect to input {j} lie in \
        [{showShort lo}, {showShort hi}], which does not show it \
        {if inc then "increasing" else "decreasing"}; a smaller box may"

/-- Validate a raw `net-graph-slopes` certificate. -/
def verifySlopes (c : SlopesLit) : Except String VerifiedSlopes := do
  unless c.kind = "net-graph-slopes" do
    throw s!"kind: expected \"net-graph-slopes\", got \"{c.kind}\""
  let n := c.inputLow.size
  unless 0 < n do throw "inputLow: at least one input"
  unless 0 < c.nodes.size do throw "nodes: at least one operation"
  unless c.lipschitz.isSome || c.monotone.any (0 < ·.size) do
    throw "lipschitz, monotone: at least one claim expected"
  checkVector "inputLow" c.inputLow n
  checkVector "inputHigh" c.inputHigh n
  let mut sizes : Array Nat := #[n]
  let mut ops : Array GOp := #[]
  for o in c.nodes, k in [0:c.nodes.size] do
    let (op, m) ← readOp k o sizes
    if o.op = "softmax" then
      throw s!"nodes[{k}].op: softmax has no slope bounds here; bound the scores before it"
    ops := ops.push op
    sizes := sizes.push m
  let width := sizes.back!
  let l := c.inputLow.map RatLit.toRat
  let u := c.inputHigh.map RatLit.toRat
  for a in l, b in u, j in [0:n] do
    unless decide (a ≤ b) do throw s!"inputHigh[{j}]: {showShort b} is below inputLow[{j}]"
  let L ← match c.lipschitz with
    | none => pure #[]
    | some L => do
      checkMatrix "lipschitz" L width n
      pure (L.map (·.map RatLit.toRat))
  let mut mono : List (Nat × Nat × Bool) := []
  for m in c.monotone.getD #[], i in [0:(c.monotone.getD #[]).size] do
    unless m.output < width do throw s!"monotone[{i}].output: {width} outputs"
    unless m.input < n do throw s!"monotone[{i}].input: {n} inputs"
    let inc ← match m.direction with
      | "increasing" => pure true
      | "decreasing" => pure false
      | d => throw s!"monotone[{i}].direction: \"increasing\" or \"decreasing\", got \"{d}\""
    mono := mono ++ [(m.output, m.input, inc)]
  let trained ← match c.training with
    | none => pure false
    | some t => do
      let train := t.toList.map ratList
      unless decide (TrainingCovers train l.toList u.toList) do
        throw "inputLow, inputHigh: the box goes outside the range of the training inputs \
          (a network is not validated there)"
      pure true
  if hok : SlopesCheck ops.toList l u L mono then
    pure ⟨ops.toList, l, u, L, mono, trained, hok⟩
  else
    let r := outSlopes ops.toList l u
    unless r.1 do throw "nodes: an operation failed its conditions"
    slopesWhy r.2 n L mono
    throw "internal: slopes"

/-- `verifySlopes` of a certificate's JSON value. -/
def verifySlopesOfJson (j : Json) : Except String VerifiedSlopes := do
  let cert ← fromJson? (α := SlopesLit) j
  verifySlopes cert

/-- Parse a JSON string and `verifySlopes` it. -/
def verifySlopesJson (s : String) : Except String VerifiedSlopes := do
  let j ← Json.parse s
  verifySlopesOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreNeuralNetSlopes

open Englib.Run Englib.Cert

/-- Checks `net-graph-slopes` certificates. -/
def checkSlopes : KindCheck := .json fun j => do
  let V ← verifySlopesOfJson j
  let what := (if V.L.size > 0 then ["Lipschitz"] else []) ++
    (if V.mono.length > 0 then [s!"{V.mono.length} monotone"] else [])
  pure ("slopes bounded",
    s!"  ({", ".intercalate what}; {V.ops.length} operations\
      {if V.trained then "; within the training range" else ""}; ",
    ["the network means its value over the real numbers: rounding in floating point is not \
        included",
      "the operations are those of the deployed network (the checker trusts them)",
      "whether the network is an accurate model is a validation question"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "net-graph-slopes", check := checkSlopes }]

end Englib.Cert.Kinds.CoreNeuralNetSlopes
