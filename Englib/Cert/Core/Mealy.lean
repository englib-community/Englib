/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Mealy.Defs
public import Std.Data.HashMap

/-!
# Mealy machines: equivalence and conformance (JSON)

The certificate kind `mealy-equivalence` (`Englib.Core.Mealy`): two Mealy machines over the same
inputs and outputs, and a relation between their states that contains the pair of initial
states and is closed under every input with equal outputs.

```json
{ "kind": "mealy-equivalence", "claim": "equivalent",
  "inputs": ["coin", "push"], "outputs": ["unlock", "lock", "none"],
  "left": { "states": ["locked", "unlocked"], "initial": "locked",
            "transitions": [ {"from": "locked", "input": "coin", "to": "unlocked",
                              "output": "unlock"}, ... ] },
  "right": { ... },
  "relation": [ ["locked", "L"], ["unlocked", "U"] ] }
```

A transition not listed is not allowed. `claim` is `equivalent` (the default: the same outputs
and the same inputs allowed) or `conforms` (the right machine gives the same outputs on every
sequence the left one allows).

## Main definitions

* `Cert.MealyEquivalenceLit`, `Cert.verifyMealyEquivalenceJson`.

## Main statements

* In `Englib.Cert.Core.Mealy.Meaning`: `Cert.VerifiedMealyEquivalence.equivalent`,
  `Cert.VerifiedMealyEquivalence.conforms`.

## Tags

certificate, JSON, Mealy machine, state machine, equivalence, bisimulation, conformance
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.Mealy

/-- A transition: from a state, on an input, to a state, with an output. -/
structure MealyTransLit where
  /-- The state it leaves. -/
  «from» : String
  /-- The input read. -/
  input : String
  /-- The state it enters. -/
  to : String
  /-- The output emitted. -/
  output : String
  deriving FromJson, ToJson

/-- A machine: its states, initial state and transitions. -/
structure MealyMachineLit where
  /-- The names of the states. -/
  states : Array String
  /-- The initial state. -/
  initial : String
  /-- The transitions (at most one per state and input; those not listed are not allowed). -/
  transitions : Array MealyTransLit
  /-- A name for the machine (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- Raw (untrusted) `mealy-equivalence` certificate. -/
structure MealyEquivalenceLit where
  /-- Must be `"mealy-equivalence"`. -/
  kind : String
  /-- `"equivalent"` (default) or `"conforms"`. -/
  claim : Option String := none
  /-- The names of the inputs. -/
  inputs : Array String
  /-- The names of the outputs. -/
  outputs : Array String
  /-- The left machine (for `conforms`, the specification). -/
  left : MealyMachineLit
  /-- The right machine. -/
  right : MealyMachineLit
  /-- The relation: pairs of states, left then right. -/
  relation : Array (Array String)
  /-- A name for the comparison (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- A machine with its names. -/
structure MealyNamed where
  /-- The machine. -/
  M : Machine
  /-- The initial state. -/
  init : Nat
  /-- Number of each state name. -/
  sIdx : Std.HashMap String Nat
  /-- The raw machine. -/
  lit : MealyMachineLit

/-- Number the states of a machine and build its table. -/
def mealyNamed (side : String) (iIdx oIdx : Std.HashMap String Nat) (nI : Nat)
    (m : MealyMachineLit) : Except String MealyNamed := do
  let mut sIdx : Std.HashMap String Nat := {}
  for s in m.states, k in [0:m.states.size] do
    if sIdx.contains s then throw s!"{side}.states[{k}]: \"{s}\" is listed twice"
    sIdx := sIdx.insert s k
  let some s₀ := sIdx[m.initial]? |
    throw s!"{side}.initial: \"{m.initial}\" is not a state"
  let mut delta : Array (Array (Option (Nat × Nat))) :=
    Array.replicate m.states.size (Array.replicate nI none)
  for t in m.transitions, k in [0:m.transitions.size] do
    let w := s!"{side}.transitions[{k}]"
    let some a := sIdx[t.from]? | throw s!"{w}.from: \"{t.from}\" is not a state"
    let some b := sIdx[t.to]? | throw s!"{w}.to: \"{t.to}\" is not a state"
    let some i := iIdx[t.input]? | throw s!"{w}.input: \"{t.input}\" is not an input"
    let some o := oIdx[t.output]? | throw s!"{w}.output: \"{t.output}\" is not an output"
    if ((delta.getD a #[]).getD i none).isSome then
      throw s!"{w}: a second transition from \"{t.from}\" on \"{t.input}\" (the machine must \
        be deterministic)"
    delta := delta.modify a (·.set! i (some (b, o)))
  return ⟨⟨delta⟩, s₀, sIdx, m⟩

/-- A verified `mealy-equivalence` certificate. -/
structure VerifiedMealyEquivalence where
  /-- The left machine. -/
  L : Machine
  /-- The right machine. -/
  R : Machine
  /-- The claim. -/
  claim : Claim
  /-- The number of inputs. -/
  nI : Nat
  /-- The initial state of the left machine. -/
  s₀ : Nat
  /-- The initial state of the right machine. -/
  t₀ : Nat
  /-- The relation. -/
  rel : Relation
  /-- **Proof**: the check passes. -/
  ok : rel.check L R claim nI s₀ t₀ = true

/-- The shortest sequence of inputs that tells the two machines apart, found by a search over
pairs of states from the initial pair (for messages only): the inputs, and what each machine
does on the last one. -/
def mealyWitness (l r : MealyNamed) (claim : Claim) (lit : MealyEquivalenceLit) :
    Option String := Id.run do
  let nI := lit.inputs.size
  let mut seen : Std.HashMap (Nat × Nat) (Option (Nat × Nat × Nat)) := {}
  seen := seen.insert (l.init, r.init) none
  let mut queue : Array (Nat × Nat) := #[(l.init, r.init)]
  let mut head := 0
  let fuel := queue.size + 1000000
  for _ in [0:fuel] do
    if h : head < queue.size then
      let (a, b) := queue[head]
      head := head + 1
      for i in [0:nI] do
        let bad : Option String := match l.M.step a i, r.M.step b i with
          | none, none => none
          | none, some _ => if claim == .conforms then none else some "only the right allows it"
          | some _, none => some "only the left allows it"
          | some (_, o₁), some (_, o₂) =>
            if o₁ == o₂ then none
            else some s!"the left outputs \"{lit.outputs.getD o₁ "?"}\", the right \
              \"{lit.outputs.getD o₂ "?"}\""
        if let some why := bad then
          -- the path back to the initial pair
          let mut path : List String := [lit.inputs.getD i "?"]
          let mut cur := (a, b)
          for _ in [0:queue.size] do
            match seen.getD cur none with
            | some (pa, pb, j) => path := lit.inputs.getD j "?" :: path; cur := (pa, pb)
            | none => break
          return some s!"the machines differ: after the inputs \
            [{", ".intercalate path}], {why}"
        if let (some (a', _), some (b', _)) := (l.M.step a i, r.M.step b i) then
          unless seen.contains (a', b') do
            seen := seen.insert (a', b') (some (a, b, i))
            queue := queue.push (a', b')
    else break
  return none

/-- Validate a raw `mealy-equivalence` certificate. -/
def verifyMealyEquivalence (cert : MealyEquivalenceLit) :
    Except String VerifiedMealyEquivalence := do
  unless cert.kind = "mealy-equivalence" do
    throw s!"kind: expected \"mealy-equivalence\", got \"{cert.kind}\""
  let claim ← match cert.claim with
    | none | some "equivalent" => pure Claim.equivalent
    | some "conforms" => pure Claim.conforms
    | some c => throw s!"claim: \"{c}\" is neither \"equivalent\" nor \"conforms\""
  let mut iIdx : Std.HashMap String Nat := {}
  for s in cert.inputs, k in [0:cert.inputs.size] do
    if iIdx.contains s then throw s!"inputs[{k}]: \"{s}\" is listed twice"
    iIdx := iIdx.insert s k
  let mut oIdx : Std.HashMap String Nat := {}
  for s in cert.outputs, k in [0:cert.outputs.size] do
    if oIdx.contains s then throw s!"outputs[{k}]: \"{s}\" is listed twice"
    oIdx := oIdx.insert s k
  let nI := cert.inputs.size
  let l ← mealyNamed "left" iIdx oIdx nI cert.left
  let r ← mealyNamed "right" iIdx oIdx nI cert.right
  let mut pairs : Array (Nat × Nat) := #[]
  let mut where_ : Std.HashMap (Nat × Nat) Nat := {}
  for q in cert.relation, k in [0:cert.relation.size] do
    unless q.size = 2 do throw s!"relation[{k}]: give two states, left then right"
    let some a := l.sIdx[q[0]!]? | throw s!"relation[{k}][0]: \"{q[0]!}\" is not a left state"
    let some b := r.sIdx[q[1]!]? | throw s!"relation[{k}][1]: \"{q[1]!}\" is not a right state"
    unless where_.contains (a, b) do where_ := where_.insert (a, b) pairs.size
    pairs := pairs.push (a, b)
  let rel : Relation := ⟨pairs, fun q => where_.getD q pairs.size⟩
  if h : rel.check l.M r.M claim nI l.init r.init = true then
    return ⟨l.M, r.M, claim, nI, l.init, r.init, rel, h⟩
  if let some w := mealyWitness l r claim cert then throw w
  if !rel.has (l.init, r.init) then
    throw s!"relation: the pair of initial states (\"{cert.left.initial}\", \
      \"{cert.right.initial}\") is missing"
  for q in pairs do
    for i in [0:nI] do
      unless rel.stepOk l.M r.M claim q.1 q.2 i do
        let nm (m : MealyNamed) (s : Nat) := m.lit.states.getD s "?"
        let next := match l.M.step q.1 i, r.M.step q.2 i with
          | some (a', _), some (b', _) =>
            s!"steps to (\"{nm l a'}\", \"{nm r b'}\"), which is not in the relation"
          | _, _ => "is not matched"
        throw s!"relation: the pair (\"{nm l q.1}\", \"{nm r q.2}\") on \
          \"{cert.inputs.getD i "?"}\" {next}"
  throw "relation: the check failed"

/-- `verifyMealyEquivalence` of a certificate's JSON value. -/
def verifyMealyEquivalenceOfJson (j : Json) : Except String VerifiedMealyEquivalence := do
  verifyMealyEquivalence (← fromJson? (α := MealyEquivalenceLit) j)

/-- Parse a JSON string and `verifyMealyEquivalence` it. -/
def verifyMealyEquivalenceJson (s : String) : Except String VerifiedMealyEquivalence := do
  verifyMealyEquivalence (← fromJson? (α := MealyEquivalenceLit) (← Json.parse s))

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreMealy

open Englib.Run Englib.Cert

/-- Checks `mealy-equivalence` certificates. -/
def checkMealyEquivalence : KindCheck := .json fun j => do
  let V ← verifyMealyEquivalenceOfJson j
  let what := if V.claim == .conforms then
    "the right machine gives the same outputs on every input sequence the left one allows"
  else "the two machines give the same outputs on every input sequence"
  pure (if V.claim == .conforms then "conforms" else "equivalent",
    s!"  ({what}; {V.rel.pairs.size} pairs of states; ",
    ["the machines are those given: that they describe the model and the code (how they were \
       extracted or learned) is not checked"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "mealy-equivalence", check := checkMealyEquivalence }]

end Englib.Cert.Kinds.CoreMealy
