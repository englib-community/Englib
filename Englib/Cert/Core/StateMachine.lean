/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.StateMachine.Defs
public import Std.Data.HashMap

/-!
# State machines with integer variables (JSON)

The certificate kind `state-machine` (`Englib.Core.StateMachine`): a machine with states,
events, variables with ranges (integers, or the values of an enumeration), and transitions with
interval guards and affine assignments; and the claims proved of it, among `deterministic`,
`no-deadlock` (with a tree of splits for each state that is not final) and `reachable` (with a
run to each state).

```json
{ "kind": "state-machine", "claims": ["deterministic", "no-deadlock", "reachable"],
  "states": ["idle", "filling", "full"], "final": [], "initial": "idle",
  "events": ["start", "tick", "stop"],
  "variables": [ {"name": "level", "low": 0, "high": 100, "initial": 0},
                 {"name": "mode", "values": ["auto", "manual"], "initial": "auto"} ],
  "transitions": [
    { "from": "filling", "event": "tick", "to": "filling",
      "guard": [ {"variable": "level", "low": 0, "high": 89} ],
      "effect": [ {"variable": "level", "const": 10,
                   "terms": [ {"variable": "level", "coefficient": 1} ]} ] }, ... ],
  "noDeadlock": [ {"state": "idle", "tree": {"split": "level", "at": 89,
                                             "le": {"leaf": 0}, "gt": {"leaf": 1}}} ],
  "runs": [ {"state": "idle", "values": [0, "auto"], "parent": null, "transition": null},
            {"state": "filling", "values": [0, "auto"], "parent": 0, "transition": 2} ] }
```

A guard condition gives `low`, `high` or both (an integer, or a value of the enumeration); a
variable it does not mention may take any value of its range. Transitions are numbered in the
order given.

## Main definitions

* `Cert.StateMachineLit`, `Cert.verifyStateMachineJson`.

## Main statements

* In `Englib.Cert.Core.StateMachine.Meaning`: `Cert.VerifiedStateMachine.deterministic`,
  `Cert.VerifiedStateMachine.no_deadlock`, `Cert.VerifiedStateMachine.reachable`.

## Tags

certificate, JSON, state machine, determinism, deadlock, reachability, guard
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.StateMachine Englib.StateMachine.Machine

/-- A variable: its name, its range (`low` and `high`, or the `values` of an enumeration, coded
0, 1, … in order) and its initial value. -/
structure SmVarLit where
  /-- The name. -/
  name : String
  /-- The least value (integers). -/
  low : Option Int := none
  /-- The greatest value (integers). -/
  high : Option Int := none
  /-- The values of an enumeration. -/
  values : Option (Array String) := none
  /-- The initial value. -/
  initial : Json
  deriving FromJson, ToJson

/-- A condition of a guard: the variable lies between `low` and `high` (either may be absent). -/
structure SmCondLit where
  /-- The variable. -/
  «variable» : String
  /-- The least value allowed. -/
  low : Option Json := none
  /-- The greatest value allowed. -/
  high : Option Json := none
  deriving FromJson, ToJson

/-- A term `coefficient · variable` of an assignment. -/
structure SmTermLit where
  /-- The variable. -/
  «variable» : String
  /-- Its coefficient. -/
  coefficient : Int
  deriving FromJson, ToJson

/-- An assignment `variable := const + Σ coefficient · variable` (on the values before the
transition). -/
structure SmAssignLit where
  /-- The variable assigned. -/
  «variable» : String
  /-- The constant (an integer, or a value of the enumeration). -/
  const : Option Json := none
  /-- The terms. -/
  terms : Option (Array SmTermLit) := none
  deriving FromJson, ToJson

/-- A transition. -/
structure SmTransLit where
  /-- The state it leaves. -/
  «from» : String
  /-- The event. -/
  event : String
  /-- The state it enters. -/
  to : String
  /-- The guard (all must hold; absent: always). -/
  guard : Option (Array SmCondLit) := none
  /-- The assignments (done together). -/
  effect : Option (Array SmAssignLit) := none
  deriving FromJson, ToJson

/-- The tree of a state for `no-deadlock`. -/
structure SmCoverLit where
  /-- The state. -/
  state : String
  /-- The tree: `{"leaf": t}` or `{"split": variable, "at": value, "le": tree, "gt": tree}`. -/
  tree : Json
  deriving FromJson, ToJson

/-- A step of a run for `reachable`. -/
structure SmRunLit where
  /-- The state reached. -/
  state : String
  /-- The values reached, in the order of the variables. -/
  values : Array Json
  /-- The earlier step it comes from (absent or `null`: the start). -/
  parent : Option Nat := none
  /-- The transition taken from there. -/
  transition : Option Nat := none
  deriving FromJson, ToJson

/-- Raw (untrusted) `state-machine` certificate. -/
structure StateMachineLit where
  /-- Must be `"state-machine"`. -/
  kind : String
  /-- The claims: among `"deterministic"`, `"no-deadlock"` and `"reachable"`. -/
  claims : Array String
  /-- The names of the states. -/
  states : Array String
  /-- The final states (exempt from `no-deadlock`). -/
  final : Option (Array String) := none
  /-- The initial state. -/
  initial : String
  /-- The names of the events. -/
  events : Array String
  /-- The variables. -/
  variables : Option (Array SmVarLit) := none
  /-- The transitions. -/
  transitions : Array SmTransLit
  /-- For `no-deadlock`: a tree for each state that is not final. -/
  noDeadlock : Option (Array SmCoverLit) := none
  /-- For `reachable`: the steps of runs. -/
  runs : Option (Array SmRunLit) := none
  /-- A name for the machine (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- A verified `state-machine` certificate: the machine and a proof of each claim made. -/
structure VerifiedStateMachine where
  /-- The machine (transitions sorted by state and event). -/
  M : Machine
  /-- The final states. -/
  final : Nat → Bool
  /-- `deterministic` was claimed. -/
  det : Bool
  /-- `no-deadlock` was claimed. -/
  live : Bool
  /-- `reachable` was claimed. -/
  reach : Bool
  /-- The group starts of the determinism check. -/
  start : Nat → Nat
  /-- The trees of the states. -/
  cover : Nat → Cover
  /-- The steps of the runs. -/
  w : Array Witness
  /-- Where the step of each state is. -/
  wit : Nat → Nat
  /-- **Proof**: determinism, if claimed. -/
  okDet : det = true → M.deterministic start = true
  /-- **Proof**: no deadlock in any state that is not final, if claimed. -/
  okLive : live = true → ∀ s < M.nS, final s = false → M.covers s M.rangeCell (cover s) = true
  /-- **Proof**: every state reachable, if claimed. -/
  okReach : reach = true → M.reachable w wit = true

/-- The names of a machine, for reading values and writing messages. -/
structure SmNames where
  /-- Number of each state. -/
  sIdx : Std.HashMap String Nat
  /-- Number of each event. -/
  eIdx : Std.HashMap String Nat
  /-- Number of each variable. -/
  vIdx : Std.HashMap String Nat
  /-- The raw certificate. -/
  lit : StateMachineLit

/-- A value of variable `x`: an integer, or a value of its enumeration. -/
def smValue (lit : StateMachineLit) (what : String) (x : Nat) (j : Json) : Except String Int := do
  let v := (lit.variables.getD #[]).getD x { name := "?", initial := Json.null }
  match j, v.values with
  | .str s, some vals =>
    match vals.findIdx? (· == s) with
    | some k => pure k
    | none => throw s!"{what}: \"{s}\" is not a value of {v.name}"
  | .str s, none => throw s!"{what}: \"{s}\" is not an integer ({v.name} is not an enumeration)"
  | j, _ => match j.getInt? with
    | .ok i => pure i
    | .error _ => throw s!"{what}: an integer or a value of the enumeration expected"

/-- Read a tree of splits; transitions are renumbered by `perm` (place given ↦ place sorted). -/
partial def smCover (n : SmNames) (perm : Array Nat) (what : String) (j : Json) :
    Except String Cover := do
  if let .ok t := j.getObjVal? "leaf" then
    let t ← match t.getNat? with
      | .ok t => pure t
      | .error _ => throw s!"{what}.leaf: a transition number expected"
    unless t < perm.size do throw s!"{what}.leaf: {t} is not a transition"
    return .leaf perm[t]!
  let x ← match j.getObjVal? "split" with
    | .ok (.str s) => match n.vIdx[s]? with
      | some x => pure x
      | none => throw s!"{what}.split: \"{s}\" is not a variable"
    | _ => throw s!"{what}: give \"leaf\", or \"split\", \"at\", \"le\" and \"gt\""
  let c ← smValue n.lit s!"{what}.at" x (j.getObjValD "at")
  let le ← smCover n perm s!"{what}.le" (j.getObjValD "le")
  let gt ← smCover n perm s!"{what}.gt" (j.getObjValD "gt")
  return .split x c le gt

/-- A transition as text: `n: from --event--> to`. -/
def smTransText (lit : StateMachineLit) (i : Nat) : String :=
  match lit.transitions[i]? with
  | some t => s!"{i}: {t.from} --{t.event}--> {t.to}"
  | none => s!"{i}"

/-- Values as text. -/
def smValuesText (lit : StateMachineLit) (v : Nat → Int) : String :=
  let vars := lit.variables.getD #[]
  ", ".intercalate <| (List.range vars.size).map fun x =>
    let var := vars.getD x { name := "?", initial := Json.null }
    let shown := match var.values with
      | some vals => vals.getD (v x).toNat (toString (v x))
      | none => toString (v x)
    s!"{var.name} = {shown}"

/-- Where a tree fails (for messages): the piece of values of the first leaf or split that does
not pass, as its least values, and why. -/
def smCoverError (M : Machine) (lit : StateMachineLit) (back : Array Nat) (s : Nat) :
    (Nat → Int × Int) → Cover → Option String
  | b, .leaf t =>
    if M.covers s b (.leaf t) then none
    else
      let lowest := smValuesText lit fun x => (b x).1
      if t ≥ M.trans.size then some s!"no transition is given for the values from {lowest}"
      else if (M.tr t).src != s then
        some s!"transition {smTransText lit (back.getD t t)} does not leave this state"
      else some s!"some values from {lowest} (up to {smValuesText lit fun x => (b x).2}) are \
        outside the guard of transition {smTransText lit (back.getD t t)}"
  | b, .split x c le gt =>
    if x ≥ M.nV then some s!"a split on a variable that does not exist"
    else (smCoverError M lit back s (setCell b x ((b x).1, c)) le).orElse fun _ =>
      smCoverError M lit back s (setCell b x (c + 1, (b x).2)) gt

/-- Validate a raw `state-machine` certificate. -/
def verifyStateMachine (cert : StateMachineLit) : Except String VerifiedStateMachine := do
  let variables := cert.variables.getD #[]
  let finalL := cert.final.getD #[]
  let noDeadlock := cert.noDeadlock.getD #[]
  let runs := cert.runs.getD #[]
  unless cert.kind = "state-machine" do
    throw s!"kind: expected \"state-machine\", got \"{cert.kind}\""
  for c in cert.claims, k in [0:cert.claims.size] do
    unless c ∈ ["deterministic", "no-deadlock", "reachable"] do
      throw s!"claims[{k}]: \"{c}\" is not deterministic, no-deadlock or reachable"
  if cert.claims.isEmpty then throw "claims: give at least one"
  let index (what : String) (xs : Array String) : Except String (Std.HashMap String Nat) := do
    let mut m : Std.HashMap String Nat := {}
    for s in xs, k in [0:xs.size] do
      if m.contains s then throw s!"{what}[{k}]: \"{s}\" is listed twice"
      m := m.insert s k
    return m
  let sIdx ← index "states" cert.states
  let eIdx ← index "events" cert.events
  let vIdx ← index "variables" (variables.map (·.name))
  let n : SmNames := ⟨sIdx, eIdx, vIdx, cert⟩
  let state (what s : String) : Except String Nat := match sIdx[s]? with
    | some i => pure i
    | none => throw s!"{what}: \"{s}\" is not a state"
  let var (what s : String) : Except String Nat := match vIdx[s]? with
    | some i => pure i
    | none => throw s!"{what}: \"{s}\" is not a variable"
  -- ranges and initial values
  let mut range : Array (Int × Int) := #[]
  let mut initVal : Array Int := #[]
  for v in variables, x in [0:variables.size] do
    let r ← match v.values, v.low, v.high with
      | some vals, none, none =>
        if vals.isEmpty then throw s!"variables[{x}].values: give at least one" else
        pure ((0 : Int), (vals.size - 1 : Int))
      | none, some lo, some hi =>
        if lo > hi then throw s!"variables[{x}]: low {lo} is above high {hi}" else pure (lo, hi)
      | _, _, _ => throw s!"variables[{x}]: give low and high, or values"
    range := range.push r
    initVal := initVal.push (← smValue cert s!"variables[{x}].initial" x v.initial)
  -- transitions, then sorted by state and event
  let mut ts : Array (Trans × Nat) := #[]
  for t in cert.transitions, i in [0:cert.transitions.size] do
    let w := s!"transitions[{i}]"
    let src ← state s!"{w}.from" t.from
    let dst ← state s!"{w}.to" t.to
    let ev ← match eIdx[t.event]? with
      | some e => pure e
      | none => throw s!"{w}.event: \"{t.event}\" is not an event"
    let mut guard := range
    let tg := t.guard.getD #[]
    for c in tg, k in [0:tg.size] do
      let x ← var s!"{w}.guard[{k}].variable" c.«variable»
      let (lo, hi) := guard[x]!
      let lo ← match c.low with
        | some j => do pure (max lo (← smValue cert s!"{w}.guard[{k}].low" x j))
        | none => pure lo
      let hi ← match c.high with
        | some j => do pure (min hi (← smValue cert s!"{w}.guard[{k}].high" x j))
        | none => pure hi
      guard := guard.set! x (lo, hi)
    let mut effect : List Assign := []
    let te := t.effect.getD #[]
    for a in te, k in [0:te.size] do
      let x ← var s!"{w}.effect[{k}].variable" a.«variable»
      if effect.any (·.var == x) then
        throw s!"{w}.effect[{k}]: \"{a.«variable»}\" is assigned twice"
      let k0 ← smValue cert s!"{w}.effect[{k}].const" x (a.const.getD (Json.num 0))
      let mut terms : List (Int × Nat) := []
      let ats := a.terms.getD #[]
      for tm in ats, m in [0:ats.size] do
        let y ← var s!"{w}.effect[{k}].terms[{m}].variable" tm.«variable»
        terms := terms ++ [(tm.coefficient, y)]
      effect := effect ++ [⟨x, terms, k0⟩]
    ts := ts.push (⟨src, ev, guard, dst, effect⟩, i)
  let sorted := ts.qsort fun a b => a.1.src < b.1.src || (a.1.src == b.1.src && a.1.ev < b.1.ev)
  let trans := sorted.map (·.1)
  -- perm: place given ↦ place sorted; back: place sorted ↦ place given
  let back := sorted.map (·.2)
  let mut perm := Array.replicate trans.size 0
  for k in [0:back.size] do perm := perm.set! back[k]! k
  let M : Machine := ⟨cert.states.size, range, ← state "initial" cert.initial, initVal, trans⟩
  let given (i : Nat) := smTransText cert (back.getD i i)
  -- determinism: group starts
  let mut starts : Array Nat := #[]
  for i in [0:trans.size] do
    if i == 0 || !sameKey (M.tr (i - 1)) (M.tr i) then starts := starts.push i
    else starts := starts.push starts[i - 1]!
  let start (i : Nat) : Nat := starts.getD i 0
  let det := cert.claims.contains "deterministic"
  if det && !M.deterministic start then
    for i in [0:trans.size] do
      for j in [start i:i] do
        unless M.disjoint (M.tr j).guard (M.tr i).guard do
          let g := (M.tr j).guard
          let h := (M.tr i).guard
          let pt (x : Nat) : Int :=
            max (max (g.getD x (0, 0)).1 (h.getD x (0, 0)).1) (M.rangeCell x).1
          throw s!"not deterministic: transitions {given j} and {given i} can both be \
            enabled, for example with {smValuesText cert pt}"
    throw "not deterministic: the check failed"
  -- no deadlock
  let mut finals : Array Bool := Array.replicate cert.states.size false
  for s in finalL, k in [0:finalL.size] do
    finals := finals.set! (← state s!"final[{k}]" s) true
  let final (s : Nat) : Bool := finals.getD s false
  let live := cert.claims.contains "no-deadlock"
  let mut covers : Array Cover := Array.replicate cert.states.size (.leaf trans.size)
  for c in noDeadlock, k in [0:noDeadlock.size] do
    let s ← state s!"noDeadlock[{k}].state" c.state
    covers := covers.set! s (← smCover n perm s!"noDeadlock[{k}].tree" c.tree)
  let cover (s : Nat) : Cover := covers.getD s (.leaf trans.size)
  if live then
    for s in [0:M.nS] do
      if !final s && !M.covers s M.rangeCell (cover s) then
        let why := (smCoverError M cert back s M.rangeCell (cover s)).getD "the check failed"
        throw s!"no-deadlock: state \"{cert.states.getD s "?"}\": {why}"
  -- reachability
  let reach := cert.claims.contains "reachable"
  let mut w : Array Witness := #[]
  for r in runs, k in [0:runs.size] do
    let s ← state s!"runs[{k}].state" r.state
    let mut vals : Array Int := #[]
    for j in r.values, x in [0:r.values.size] do
      vals := vals.push (← smValue cert s!"runs[{k}].values[{x}]" x j)
    let t ← match r.transition with
      | some t => if t < perm.size then pure perm[t]! else
          throw s!"runs[{k}].transition: {t} is not a transition"
      | none => pure trans.size
    w := w.push ⟨s, vals, r.parent, t⟩
  let mut wits : Array Nat := Array.replicate cert.states.size w.size
  for k in [0:w.size] do
    let s := (w.getD k ⟨0, #[], none, 0⟩).state
    if wits.getD s w.size == w.size then wits := wits.set! s k
  let wit (s : Nat) : Nat := wits.getD s w.size
  if reach && !M.reachable w wit then
    for k in [0:w.size] do
      unless M.witnessOk w k do
        let st := (runs.map (·.state)).getD k "?"
        throw s!"reachable: runs[{k}] (state \"{st}\") is not the start, nor \
          one step from an earlier step by an enabled transition leaving its state that leads \
          to this state and these values within range"
    let missing := (List.range M.nS).filter fun s => wit s == w.size
    throw s!"reachable: no run reaches \
      {", ".intercalate (missing.map fun s => s!"\"{cert.states.getD s "?"}\"")}"
  if hd : det = true → M.deterministic start = true then
    if hl : live = true → ∀ s < M.nS, final s = false →
        M.covers s M.rangeCell (cover s) = true then
      if hr : reach = true → M.reachable w wit = true then
        return ⟨M, final, det, live, reach, start, cover, w, wit, hd, hl, hr⟩
  throw "the check failed"

/-- `verifyStateMachine` of a certificate's JSON value. -/
def verifyStateMachineOfJson (j : Json) : Except String VerifiedStateMachine := do
  verifyStateMachine (← fromJson? (α := StateMachineLit) j)

/-- Parse a JSON string and `verifyStateMachine` it. -/
def verifyStateMachineJson (s : String) : Except String VerifiedStateMachine := do
  verifyStateMachine (← fromJson? (α := StateMachineLit) (← Json.parse s))

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreStateMachine

open Englib.Run Englib.Cert

/-- Checks `state-machine` certificates. -/
def checkStateMachine : KindCheck := .json fun j => do
  let V ← verifyStateMachineOfJson j
  let claims := (if V.det then ["deterministic"] else []) ++
    (if V.live then ["no deadlock"] else []) ++ (if V.reach then ["every state reachable"] else [])
  pure (", ".intercalate claims,
    s!"  ({V.M.nS} states, {V.M.trans.size} transitions, for all values within the ranges; ",
    ["the machine is the one given: that it describes the model or the code is not checked",
      "that the assignments keep all values within range is checked only along the runs given"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "state-machine", check := checkStateMachine }]

end Englib.Cert.Kinds.CoreStateMachine
