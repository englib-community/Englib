/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.Equivalence
public import Englib.Electronics.Property

/-!
# Logic-property certificates (JSON)

A `logic-property` certificate gives a netlist with flip-flops (each with its value after
reset), the nets that must be 1 at every clock step after reset (*properties*: assertions such
as "the rate stays within 0 to 1200"), and SAT proofs of that by k-induction. It can also give
*covers*: an input sequence after which a net is 1 (an event that can happen).

```json
{ "kind": "logic-property",
  "netlist": {"inputs": ["en"], "outputs": ["q"], "gates": […],
              "flipFlops": [{"id": "r0", "d": "n0", "q": "q", "init": 0}]},
  "properties": ["in_range"],
  "depth": 1, "proof": "…LRAT…", "stepProof": "…LRAT…",
  "covers": [{"net": "full", "steps": ["1", "1", "1"]}] }
```

Each string of `steps` gives the inputs at one clock step, in the order of `inputs`. An optional
`invariant` (clauses of `{"net", "value"}`; a clause holds when one of its nets has its value)
helps the step leave out states that are never reached; it is proved too.

## Main definitions

* `Cert.LogicPropertyLit`, `Cert.VerifiedLogicProperty`, `Cert.verifyLogicPropertyJson`.

## Main statements

* `Cert.VerifiedLogicProperty.always`: every property net is 1 at every step after reset.
* `Cert.VerifiedLogicProperty.reached`: each cover's inputs give a run in which its net is 1.

## Tags

certificate, JSON, hardware verification, assertion, cover, k-induction, LRAT
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A literal of an invariant clause (untrusted): a net and a value. -/
structure PropLitLit where
  /-- The net's name. -/
  net : String
  /-- 0 or 1. -/
  value : ℕ
  deriving FromJson, ToJson

/-- A cover (untrusted): a net and the inputs at each clock step after reset. -/
structure CoverLit where
  /-- The net that becomes 1. -/
  net : String
  /-- The inputs at each step, as strings of `0` and `1` in the order of `inputs`. -/
  steps : Array String
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure LogicPropertyLit where
  /-- Must be `"logic-property"`. -/
  kind : String
  /-- Where the data came from, for the record only. -/
  source : Option String := none
  /-- The netlist; every flip-flop needs `init`. -/
  netlist : NetlistLit
  /-- The nets that must be 1 at every clock step after reset. -/
  properties : Array String := #[]
  /-- The depth `k` of k-induction (needed with properties). -/
  depth : Option ℕ := none
  /-- The LRAT proof of the first `k` steps after reset. -/
  proof : Option String := none
  /-- The LRAT proof of the step. -/
  stepProof : Option String := none
  /-- An invariant, as clauses of literals (optional). -/
  invariant : Option (Array (Array PropLitLit)) := none
  /-- Events that can happen. -/
  covers : Array CoverLit := #[]
  deriving ToJson

instance : FromJson LogicPropertyLit where
  fromJson? j := do
    pure { kind := ← j.getObjValAs? _ "kind", source := ← getOpt j "source" none
           netlist := ← j.getObjValAs? _ "netlist", properties := ← getOpt j "properties" #[]
           depth := ← getOpt j "depth" none, proof := ← getOpt j "proof" none
           stepProof := ← getOpt j "stepProof" none, invariant := ← getOpt j "invariant" none
           covers := ← getOpt j "covers" #[] }

/-- A checked certificate. -/
structure VerifiedLogicProperty where
  /-- The netlist. -/
  C : Netlist.Circuit
  /-- The property nets. -/
  props : List ℕ
  /-- The depth. -/
  k : ℕ
  /-- The reset state. -/
  reset : List Bool
  /-- The invariant. -/
  inv : List Netlist.InvClause
  /-- The base proof. -/
  pb : Array Std.Tactic.BVDecide.LRAT.IntAction
  /-- The step proof. -/
  ps : Array Std.Tactic.BVDecide.LRAT.IntAction
  /-- The covers: inputs at each step, and the net. -/
  covers : List (List (List Bool) × ℕ)
  /-- **Proof**: the properties. -/
  okP : props = [] ∨ Netlist.propOk C props k reset inv pb ps = true
  /-- **Proof**: the covers. -/
  okC : ∀ cv ∈ covers, Netlist.coverOk C reset cv.1 cv.2 = true

/-- **Every property net is 1 at every clock step after reset**, for every input sequence. -/
theorem VerifiedLogicProperty.always (V : VerifiedLogicProperty) {x w : ℕ → ℕ → Bool}
    (hw : V.C.Steps x w) (h0 : ∀ j < V.C.nFF, w 0 (V.C.nIn + j) = V.reset.getD j false) :
    ∀ t, ∀ p ∈ V.props, w t p = true := by
  rcases V.okP with h | h
  · intro t p hp; rw [h] at hp; simp at hp
  · exact Netlist.prop_holds h hw h0

/-- **Each cover is reached**: its inputs give a run from reset in which its net is 1 at the
last step. -/
theorem VerifiedLogicProperty.reached (V : VerifiedLogicProperty) {cv : List (List Bool) × ℕ}
    (h : cv ∈ V.covers) :
    Netlist.Run V.C V.reset cv.1 (Netlist.trace V.C V.reset cv.1) ∧
      ∃ a, (Netlist.trace V.C V.reset cv.1).getLast? = some a ∧ a.getD cv.2 false = true :=
  Netlist.cover_reached (V.okC cv h)

/-- Why the properties are not proved, found by simulation from reset: a property that becomes
0, an invariant clause that fails, or a note that none was found. -/
def propertyFailure (C : Netlist.Circuit) (names : Array String) (props : List ℕ) (k : ℕ)
    (reset : List Bool) (inv : List Netlist.InvClause) : String :=
  let ins := (List.range C.nIn).map (names.getD · "?")
  let steps := max k explainSteps
  let step (st : List Bool) (x : List Bool) : Option String × List Bool :=
    let a := C.fill x st
    let next := C.ffD.map (a.getD · false)
    match props.find? (fun p => !a.getD p false) with
    | some p => (some s!"property {names.getD p "?"} is false: it is 0", next)
    | none =>
      match inv.find? (fun cl => !cl.any fun (_, n, v) => a.getD n false == v) with
      | some cl =>
        let clauseText := " or ".intercalate (cl.map fun (_, n, v) =>
          s!"{names.getD n "?"} = {if v then 1 else 0}")
        (some s!"the invariant is false: its clause \"{clauseText}\" fails", next)
      | none => (none, next)
  match shortestProblem (testInputs C.nIn explainExhaustiveBits explainTries) reset steps step with
  | some (xs, p) => s!"{p} at clock step {xs.length} after reset. Inputs used: \
      {stepsText ins xs}"
  | none => s!"the proof is wrong: it does not show that the properties hold in the first {k} \
      clock steps after reset. Yet no input sequence of up to {steps} clock steps tried makes \
      a property 0 or the invariant fail, so the proof may be made for another netlist"

/-- Validate a raw `logic-property` certificate. -/
def verifyLogicProperty (c : LogicPropertyLit) : Except String VerifiedLogicProperty := do
  unless c.kind = "logic-property" do
    throw s!"kind: expected \"logic-property\", got \"{c.kind}\""
  let (C, names, _) ← readNetlist c.netlist.inputs c.netlist.outputs c.netlist.gates
    (c.netlist.flipFlops.getD #[])
  let reset ← resetBits "netlist" (c.netlist.flipFlops.getD #[])
  let num : Std.HashMap String ℕ := names.zipIdx.foldl (fun m e => m.insert e.1 e.2) {}
  let net (what n : String) : Except String ℕ := match num[n]? with
    | some i => pure i
    | none => throw s!"{what}: the netlist has no net {n}"
  let props ← c.properties.toList.mapM (net "properties")
  let inv ← (c.invariant.getD #[]).toList.mapM fun cl => cl.toList.mapM fun l => do
    let some v := (match l.value with | 0 => some false | 1 => some true | _ => none)
      | throw s!"invariant: value must be 0 or 1, not {l.value}"
    pure (false, ← net "invariant" l.net, v)
  let covers ← c.covers.toList.mapM fun cv => do
    let what := s!"cover {cv.net}"
    let i ← net what cv.net
    if cv.steps.isEmpty then throw s!"{what}: give the inputs of at least one clock step"
    let xs ← cv.steps.toList.zipIdx.mapM fun (sx, t) => do
      unless sx.length = C.nIn && sx.all (fun ch => ch == '0' || ch == '1') do
        throw s!"{what}, step {t + 1}: \"{sx}\" must be {C.nIn} characters 0 or 1, one per \
          input ({", ".intercalate c.netlist.inputs.toList})"
      pure (sx.toList.map (· == '1'))
    unless Netlist.coverOk C reset xs i do
      let a := (Netlist.trace C reset xs).getLast?.getD #[]
      throw s!"{what} is not reached: after the {xs.length} clock steps given, {cv.net} is \
        {if a.getD i false then 1 else 0}, not 1"
    pure (xs, i)
  match hc : covers.all (fun cv => Netlist.coverOk C reset cv.1 cv.2) with
  | false => throw "a cover is not reached"
  | true =>
  have hC : ∀ cv ∈ covers, Netlist.coverOk C reset cv.1 cv.2 = true :=
    List.all_eq_true.1 hc
  if hp : props = [] then
    return { C, props, k := 0, reset, inv, pb := #[], ps := #[], covers, okP := .inl hp,
             okC := hC }
  let some k := c.depth | throw "depth: needed with properties (the depth of k-induction)"
  let some p1 := c.proof | throw "proof: needed with properties"
  let some p2 := c.stepProof | throw "stepProof: needed with properties"
  let pb ← (parseLRAT p1).mapError ("proof: " ++ ·)
  let ps ← (parseLRAT p2).mapError ("stepProof: " ++ ·)
  let L : Netlist.Circuit := { C with outs := props }
  let R := Netlist.ones C.nIn props.length
  unless Netlist.unrollOk L R k (some (reset, [])) inv [] (List.range k) pb do
    throw (propertyFailure C names props k reset inv)
  if h : Netlist.propOk C props k reset inv pb ps = true then
    return { C, props, k, reset, inv, pb, ps, covers, okP := .inr h, okC := hC }
  else
    throw s!"stepProof is wrong: it does not show that when the properties hold for {k} clock \
      steps in a row, they also hold at the next step. This often means they hold only from \
      reset: add an invariant (a fact true in every state reached after reset)"

/-- Validate a `logic-property` certificate given as JSON text. -/
def verifyLogicPropertyJson (s : String) : Except String VerifiedLogicProperty := do
  let j ← Json.parse s
  verifyLogicProperty (← fromJson? (α := LogicPropertyLit) j)

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectronicsProperty

open Englib.Run Englib.Cert

/-- Checks `logic-property` certificates. -/
def checkLogicProperty : KindCheck := .custom fun kind contents report => do
  match verifyLogicPropertyJson contents with
  | .ok V =>
    let evidence := ["the netlist was read correctly from the design (the extraction \
        step)",
      "the properties say what the design must do (its specification)",
      "timing, voltage levels and loading are not checked"]
    let count (m : ℕ) (one many : String) := if m = 1 then s!"1 {one}" else s!"{m} {many}"
    let props := if V.props.isEmpty then "" else
      s!"{count V.props.length "property is" "properties are"} 1 at every clock step \
        after reset, for every input sequence (k-induction of depth {V.k}, checked SAT \
        proofs)"
    let covers := if V.covers.isEmpty then "" else
      s!"{if V.props.isEmpty then "" else "; "}\
        {count V.covers.length "cover is" "covers are"} reached"
    report true [("kind", kind), ("verdict", "properties hold"),
      ("evidenceNeeded", toJson evidence)]
      s!"  ({V.C.gates.length} gates, {V.C.nFF} flip-flops: {props}{covers}; evidence \
        still needed: {evidence})"
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "logic-property", check := checkLogicProperty }]

end Englib.Cert.Kinds.ElectronicsProperty
