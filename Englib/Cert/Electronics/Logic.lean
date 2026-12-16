/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electronics.Logic

/-!
# Logic certificates (JSON)

A `logic` certificate claims that two circuits of NAND gates give the same outputs for all inputs.

```json
{ "kind": "logic", "inputs": 2, "left": {"gates": [[0, 1]],
  "outputs": [2]},
  "right": {"gates": [[0, 1]], "outputs": [2]} }
```

## Main definitions

* `Cert.LogicLit`, `Cert.VerifiedLogic`, `Cert.verifyLogicJson`.

## Main statements

* `Cert.VerifiedLogic.same`: what is proved.

## Implementation notes

Values only; delays are not modelled. All inputs are tried, so their number is limited.

## Tags

certificate, JSON, logic, equivalence
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A circuit (raw). Wires are numbered: first the inputs, then one per gate. -/
structure LogicCircuitLit where
  /-- The two wires each NAND gate reads. -/
  gates : Array (Array Nat)
  /-- Output wires. -/
  outputs : Array Nat
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure LogicLit where
  /-- Must be `"logic"`. -/
  kind : String
  /-- Number of inputs. -/
  inputs : Nat
  /-- First circuit. -/
  left : LogicCircuitLit
  /-- Second circuit. -/
  right : LogicCircuitLit
  deriving FromJson, ToJson, Repr

/-- A verified logic certificate. -/
structure VerifiedLogic where
  /-- The data. -/
  data : Logic.Pair
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **The circuits give the same outputs for all inputs.** -/
theorem VerifiedLogic.same (V : VerifiedLogic) (x : Fin V.data.inputs → Bool) :
    V.data.left.eval x = V.data.right.eval x := Logic.Pair.same V.ok x

/-- Largest number of inputs tried: a limit of time, not of the model. -/
def maxLogicInputs : ℕ := 12

/-- Why a circuit is not wired, in words: the first gate that reads a wire not made yet, or an
output wire that does not exist. Wires are numbered: the inputs, then one per gate. -/
def wiringFault (n : ℕ) (r : Logic.Circuit) : String := Id.run do
  for (g, k) in r.gates.zipIdx do
    for j in [g.1, g.2] do
      unless j < n + k do
        return s!"gate {k} reads wire {j}, which comes later. A gate may only read the inputs \
          and the gates before it (here wires 0 to {n + k - 1})"
  for o in r.outputs do
    unless o < n + r.gates.length do
      return s!"output wire {o} does not exist (there are only {n + r.gates.length} wires)"
  return "a wire does not exist"

/-- The outputs of a circuit for the input bits `xs`. -/
def runOutputs (r : Logic.Circuit) (xs : List Bool) : List Bool :=
  let w := Logic.Circuit.run r.gates xs
  r.outputs.map fun o => w.getD o false

/-- The first input (all are tried) for which the circuits give different outputs, in words. -/
def logicDifference (p : Logic.Pair) : String := Id.run do
  for v in List.range (2 ^ p.inputs) do
    let xs := (List.range p.inputs).map fun i => v / 2 ^ i % 2 == 1
    let l := runOutputs p.left xs
    let r := runOutputs p.right xs
    if l != r then
      let bit (b : Bool) := if b then "1" else "0"
      let ins := ", ".intercalate ((xs.zipIdx).map fun (b, i) => s!"input {i} = {bit b}")
      if l.length != r.length then
        let count (m : ℕ) := if m = 1 then "1 output" else s!"{m} outputs"
        return s!"the left circuit has {count l.length}, the right one has {count r.length}"
      let outs := ((l.zip r).zipIdx).filterMap fun ((a, b), k) =>
        if a != b then some s!"output {k} is {bit a} on the left but {bit b} on the right"
        else none
      return s!"the two circuits are not the same: with {ins}, {", ".intercalate outs}"
  return "the circuits differ for some input"

/-- Validate a raw `logic` certificate. -/
def verifyLogic (c : LogicLit) : Except String VerifiedLogic := do
  unless c.kind = "logic" do throw s!"kind: expected \"logic\", got \"{c.kind}\""
  if maxLogicInputs < c.inputs then throw s!"inputs: more than {maxLogicInputs}"
  let circuit (name : String) (l : LogicCircuitLit) : Except String Logic.Circuit := do
    if l.outputs.isEmpty then throw s!"{name}: the circuit has no output"
    let gates ← l.gates.toList.mapM fun e => do
      unless e.size = 2 do throw s!"{name}: each gate must read two wires"
      pure (e.getD 0 0, e.getD 1 0)
    let r : Logic.Circuit := ⟨gates, l.outputs.toList⟩
    unless decide (r.Wired c.inputs) do throw s!"{name}: {wiringFault c.inputs r}"
    pure r
  let p : Logic.Pair := ⟨c.inputs, ← circuit "left" c.left, ← circuit "right" c.right⟩
  if h : p.Check then pure ⟨p, h⟩
  else throw (logicDifference p)

/-- Parse a JSON string and `verifyLogic` it. -/
def verifyLogicJson (s : String) : Except String VerifiedLogic := do
  let j ← Json.parse s
  let c ← fromJson? (α := LogicLit) j
  verifyLogic c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectronicsLogic

open Englib.Run Englib.Cert

/-- Checks `logic` certificates. -/
def checkLogic : KindCheck := .custom fun kind contents report => do
  match verifyLogicJson contents with
  | .ok V =>
    let evidence := ["the circuits are the ones built", "delays"]
    report true [("kind", kind), ("verdict", "same-outputs"),
      ("evidenceNeeded", toJson evidence)]
      (s!"  ({V.data.inputs} inputs; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "logic", check := checkLogic }]

end Englib.Cert.Kinds.ElectronicsLogic
