/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Civil.Evacuation.Defs
public import Std.Data.HashMap

/-!
# Evacuation of a building (JSON)

An `evacuation` certificate: a schedule that takes everyone in a building to a place of safety
within `T` steps (one row of `flows` per step, one entry per link: the people entering that link
during that step), and `T` steps of `step` seconds fit in the time `available`. The checker
follows the people step by step: flows within the links' capacities, nobody leaving a space who
is not in it, no space over its capacity, nobody still in a link at the end, and only places of
safety occupied after the last step.

```json
{ "kind": "evacuation",
  "spaces": [{"name": "Office", "people": {}, "capacity": {}},
             {"name": "Street", "people": {}, "exit": true}],
  "links": [{"from": "Office", "to": "Street", "capacity": {}, "delay": 3}],
  "step": {}, "available": {},
  "flows": [[{}]] }
```

## Main definitions

* `Cert.EvacuationLit`, `Cert.VerifiedEvacuation`, `Cert.verifyEvacuationJson`.

## Main statements

In `Englib.Cert.Civil.Evacuation.Meaning`:

* `Cert.VerifiedEvacuation.evacuates`: **the schedule takes everyone to a place of safety by
  step `T`** within the capacities, and `T` steps fit in the time available.
* `Cert.VerifiedEvacuation.evacuated`: the places of safety then hold everyone who was inside.

## Implementation notes

The check is linear in the number of steps times the number of spaces and links.

## Tags

certificate, evacuation, egress, flow over time, fire safety, JSON
-/

@[expose] public section

open Englib.Run Englib.Evacuation Englib.Evacuation.Building

namespace Englib.Cert

/-- A space (raw). -/
structure EvacSpaceLit where
  /-- Name. -/
  name : String
  /-- People in it at the start. -/
  people : RatLit
  /-- Most people it may hold (none: no limit). -/
  capacity : Option RatLit := none
  /-- A place of safety. -/
  exit : Option Bool := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- A link (raw): a door, a corridor or stair section, one way. -/
structure EvacLinkLit where
  /-- The space it leaves. -/
  «from» : String
  /-- The space it enters. -/
  to : String
  /-- Most people entering it in one step. -/
  capacity : RatLit
  /-- Steps to go through it (at least 1). -/
  delay : Nat
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) `evacuation` certificate. -/
structure EvacuationLit where
  /-- Must be `"evacuation"`. -/
  kind : String
  /-- The spaces. -/
  spaces : Array EvacSpaceLit
  /-- The links. -/
  links : Array EvacLinkLit
  /-- Length of a step, in seconds. -/
  step : RatLit
  /-- Time available, in seconds. -/
  available : RatLit
  /-- People entering each link at each step: one row per step. -/
  flows : Array (Array RatLit)
  deriving FromJson, ToJson, Repr

/-- A verified `evacuation` certificate. -/
structure VerifiedEvacuation where
  /-- Number of spaces. -/
  n : Nat
  /-- Names of the spaces. -/
  names : Array String
  /-- The building. -/
  B : Building n
  /-- The schedule. -/
  f : Schedule B
  /-- Number of steps. -/
  T : Nat
  /-- Length of a step, in seconds. -/
  step : Rat
  /-- Time available, in seconds. -/
  available : Rat
  /-- **Proof** of the check of the schedule. -/
  ok : B.evacBQ f T = true
  /-- **Proof** that the steps fit in the time available. -/
  in_time : (T : Rat) * step ≤ available

/-- Why `evacBQ` said no, step by step (for messages only). -/
def evacWhyNot {n : Nat} (B : Building n) (f : Schedule B) (T : Nat) (names : Array String) :
    Except String Unit := do
  let nm (i : Fin n) : String := names.getD i.val s!"{i.val}"
  let link (j : Fin B.graph.numEdges) : String :=
    s!"link {j.val} ({nm (B.graph.edge j).u} to {nm (B.graph.edge j).v})"
  for j in List.finRange B.graph.numEdges do
    unless decide (1 ≤ B.delay j) do throw s!"links[{j.val}].delay must be at least 1"
  for i in List.finRange n do
    unless decide (0 ≤ B.init i) do throw s!"spaces[{i.val}] ({nm i}): people must be ≥ 0"
    unless B.holdsB i (B.init i) do
      throw s!"spaces[{i.val}] ({nm i}): {showShort (B.init i)} people at the start, above \
        its capacity"
  let mut A := B.initArr
  for k in List.range T do
    let N := B.netMoveArr (f k) (arriving f k)
    let D := B.netMoveArr (f k) (fun _ => 0)
    for j in List.finRange B.graph.numEdges do
      let q := f k j
      unless decide (0 ≤ q) do throw s!"flows[{k}][{j.val}]: negative flow on {link j}"
      unless decide (q ≤ B.cap j) do
        throw s!"flows[{k}][{j.val}]: {showShort q} people enter {link j}, above its \
          capacity {showShort (B.cap j)}{beyondText q (B.cap j)}"
      if decide (T < k + B.delay j) && q != 0 then
        throw s!"flows[{k}][{j.val}]: people entering {link j} at step {k} come out at step \
          {k + B.delay j}, after the last step {T}"
    for i in List.finRange n do
      let d := D[i.val]?.getD 0
      let a := A[i.val]?.getD 0
      unless decide (d ≤ a) do
        throw s!"step {k}: {showShort d} people leave {nm i}, which holds only {showShort a}"
    A := nextArr (n := n) A N
    for i in List.finRange n do
      unless B.holdsB i (A[i.val]?.getD 0) do
        throw s!"time {k + 1}: {nm i} holds {showShort (A[i.val]?.getD 0)} people, above its \
          capacity"
  for i in List.finRange n do
    let a := A[i.val]?.getD 0
    unless B.exit i || a == 0 do
      throw s!"after the last step {T}: {nm i} still holds {showShort a} people and is not a \
        place of safety (add steps)"

/-- Validate a raw `evacuation` certificate. -/
def verifyEvacuation (c : EvacuationLit) : Except String VerifiedEvacuation := do
  unless c.kind = "evacuation" do
    throw s!"kind: expected \"evacuation\", got \"{c.kind}\""
  let n := c.spaces.size
  if n = 0 then throw "spaces: none given"
  let mut idx : Std.HashMap String Nat := {}
  for s in c.spaces, i in [0:n] do
    if idx.contains s.name then throw s!"spaces[{i}]: the name \"{s.name}\" is used twice"
    idx := idx.insert s.name i
    checkVector s!"spaces[{i}]" (#[s.people] ++ s.capacity.toArray) (1 + s.capacity.toArray.size)
  checkVector "step and available" #[c.step, c.available] 2
  let find (w s : String) : Except String (Fin n) :=
    match idx.get? s with
    | some i => if h : i < n then pure ⟨i, h⟩ else throw s!"{w}: no space \"{s}\""
    | none => throw s!"{w}: no space \"{s}\""
  let edges ← (c.links.toList.zip (List.range c.links.size)).mapM fun (l, j) => do
    checkVector s!"links[{j}].capacity" #[l.capacity] 1
    let u ← find s!"links[{j}].from" l.from
    let v ← find s!"links[{j}].to" l.to
    match Edge.mk? u v with
    | some e => pure e
    | none => throw s!"links[{j}]: from and to are the same space \"{l.from}\""
  let m := c.links.size
  let T := c.flows.size
  checkMatrix "flows" c.flows T m
  let F : Array (Array Rat) := c.flows.map (·.map RatLit.toRat)
  let B : Building n :=
    { graph := ⟨edges⟩
      cap := fun j => (c.links.getD j default).capacity.toRat
      delay := fun j => (c.links.getD j default).delay
      hold := fun i => (c.spaces.getD i default).capacity.map RatLit.toRat
      exit := fun i => (c.spaces.getD i default).exit.getD false
      init := fun i => (c.spaces.getD i default).people.toRat }
  let f : Schedule B := fun k j => (F.getD k #[]).getD j.val 0
  let step := c.step.toRat
  let available := c.available.toRat
  unless decide (0 < step) do throw "step must be > 0"
  let names := c.spaces.map (·.name)
  if h : B.evacBQ f T = true then
    if ht : (T : Rat) * step ≤ available then
      pure ⟨n, names, B, f, T, step, available, h, ht⟩
    else
      throw s!"{T} steps of {showShort step} s take {showShort (T * step)} s, above the \
        {showShort available} s available{beyondText (T * step) available}"
  else
    evacWhyNot B f T names
    throw "the schedule does not evacuate the building"

/-- `verifyEvacuation` of a certificate's JSON value. -/
def verifyEvacuationOfJson (j : Json) : Except String VerifiedEvacuation := do
  let c ← fromJson? (α := EvacuationLit) j
  verifyEvacuation c

/-- Parse a JSON string and `verifyEvacuation` it. -/
def verifyEvacuationJson (s : String) : Except String VerifiedEvacuation := do
  let j ← Json.parse s
  verifyEvacuationOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CivilEvacuation

open Englib.Run Englib.Cert

/-- Checks `evacuation` certificates. -/
def checkEvacuation : KindCheck := .json fun j => do
  let V ← verifyEvacuationOfJson j
  let people := ((List.finRange V.n).map V.B.init).sum
  pure ("evacuates",
    s!"  (everyone, {showShort people} people, reaches a place of safety within {V.T} steps \
      of {showShort V.step} s, {showShort (V.T * V.step)} s, within the \
      {showShort V.available} s available; ",
    ["people as a fluid: capacities per step and delays from widths, specific flows and \
       walking speeds (cite the code, or the project's choice)",
      "the time available: from fire models and tenability limits (evidence)",
      "pre-movement time and behaviour: not modelled (add them to the time needed)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "evacuation", check := checkEvacuation }]

end Englib.Cert.Kinds.CivilEvacuation
