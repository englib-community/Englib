/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Std.Data.HashMap.Basic
public import Englib.Cert.Basic
public import Englib.Practice.TraceMatrix.Defs

/-!
# Trace matrix certificates (JSON)

A `trace-matrix` certificate claims that the items of a life cycle (system requirements,
high-level requirements, low-level requirements, code, tests, ...) are traced in both directions:
every item has a link down to the next level, unless it is waived with a reason, and every item has
a link up from the level above, unless it is declared derived.

```json
{ "kind": "trace-matrix",
  "levels": ["system requirement", "high-level requirement", "test"],
  "items": [ { "id": "SR1", "level": "system requirement", "text": "stop in time" },
             { "id": "HR1", "level": "high-level requirement" },
             { "id": "T1", "level": "test", "status": "passed" } ],
  "links": [ { "from": "SR1", "to": "HR1" }, { "from": "HR1", "to": "T1" } ] }
```

An item may carry `derived: true` (a requirement that no parent asks for, to be assessed for its
effect on safety), `waiver` (a reason to leave an item untraced downward), and, at the last level,
a `status` (`passed`, `failed` or `open`): if any item has one, all of them must be `passed`.

## Main definitions

* `Cert.TraceMatrixLit`, `Cert.VerifiedTrace`, `Cert.verifyTraceJson`.

## Main statements

* `Cert.VerifiedTrace.link_adjacent`, `Cert.VerifiedTrace.down`, `Cert.VerifiedTrace.up` (in
  `Englib.Cert.Practice.TraceMatrix.Meaning`).

## Tags

certificate, JSON, traceability, requirements, derived requirement
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One item of a trace matrix (raw). -/
structure TraceItemLit where
  /-- The identifier, unique. -/
  id : String
  /-- The name of its level, one of `levels`. -/
  level : String
  /-- The item in words (for the report). -/
  text : Option String := none
  /-- A derived item: nothing above asks for it, and it is to be assessed for safety. -/
  derived : Option Bool := none
  /-- The reason why the item is not traced down. -/
  waiver : Option String := none
  /-- `passed`, `failed` or `open`, for the items of the last level (tests). -/
  status : Option String := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- One link (raw): from an item to one that implements or verifies it. -/
structure TraceLinkLit where
  /-- The item above. -/
  «from» : String
  /-- The item below, at the next level. -/
  to : String
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure TraceMatrixLit where
  /-- Must be `"trace-matrix"`. -/
  kind : String
  /-- The names of the levels, from the top to the bottom. -/
  levels : Array String
  /-- The items. -/
  items : Array TraceItemLit
  /-- The links. -/
  links : Array TraceLinkLit
  deriving FromJson, ToJson, Repr

/-- A verified trace matrix. -/
structure VerifiedTrace where
  /-- Number of items. -/
  n : Nat
  /-- The matrix. -/
  data : Trace.Matrix n
  /-- **Proof** of the check (`Trace.Matrix.check_iff`). -/
  ok : data.check = true
  /-- The levels, for the report. -/
  names : Array String
  /-- The items, for the report. -/
  items : Array TraceItemLit

/-- How many problems a refusal lists at most. -/
def traceShown : Nat := 5

/-- Validate a raw `trace-matrix` certificate. -/
def verifyTrace (c : TraceMatrixLit) : Except String VerifiedTrace := do
  unless c.kind = "trace-matrix" do
    throw s!"kind: expected \"trace-matrix\", got \"{c.kind}\""
  let n := c.items.size
  if c.levels.size < 2 then throw "levels: at least two levels are needed"
  let mut lv : Std.HashMap String Nat := {}
  for l in c.levels do
    if lv.contains l then throw s!"levels: \"{l}\" is listed twice"
    lv := lv.insert l lv.size
  let mut index : Std.HashMap String Nat := {}
  let mut levelOf : Array Nat := #[]
  for x in c.items do
    if index.contains x.id then throw s!"items: \"{x.id}\" is listed twice"
    index := index.insert x.id index.size
    match lv.get? x.level with
    | some q => levelOf := levelOf.push q
    | none => throw s!"item \"{x.id}\": there is no level \"{x.level}\" in \"levels\""
  let top := c.levels.size - 1
  let mut links : List (Fin n × Fin n) := []
  let mut pairs : Array (Nat × Nat) := #[]
  for l in c.links do
    match index.get? l.from, index.get? l.to with
    | some a, some b =>
      if hn : a < n ∧ b < n then links := (⟨a, hn.1⟩, ⟨b, hn.2⟩) :: links
      pairs := pairs.push (a, b)
    | none, _ => throw s!"link: there is no item \"{l.from}\""
    | _, none => throw s!"link: there is no item \"{l.to}\""
  let mut bad : Array String := #[]
  let mut down := Array.replicate n false
  let mut up := Array.replicate n false
  for (a, b) in pairs do
    if levelOf.getD b 0 != levelOf.getD a 0 + 1 then
      bad := bad.push s!"the link \"{(c.items.getD a default).id}\" to \
        \"{(c.items.getD b default).id}\" does not join neighbouring levels"
    down := down.set! a true
    up := up.set! b true
  for x in c.items, k in [0:n] do
    let q := levelOf.getD k 0
    if q < top && !down.getD k false && x.waiver.isNone then
      bad := bad.push s!"\"{x.id}\" ({x.level}) is not traced down: no link, and no waiver"
    if 0 < q && !up.getD k false && x.derived != some true then
      bad := bad.push s!"\"{x.id}\" ({x.level}) has no parent: it is not traced up, and not \
        marked derived"
  let statuses := c.items.filterMap (·.status)
  unless statuses.isEmpty do
    for x in c.items do
      if levelOf.getD (index.getD x.id 0) 0 == top then
        match x.status with
        | some "passed" => pure ()
        | some s => bad := bad.push s!"\"{x.id}\" is {s}"
        | none => bad := bad.push s!"\"{x.id}\" has no status (some items have one)"
  unless bad.isEmpty do
    let more := if bad.size > traceShown then s!" (and {bad.size - traceShown} more)" else ""
    throw s!"{bad.size} problem{if bad.size = 1 then "" else "s"} in the trace matrix: \
      {"; ".intercalate (bad.toList.take traceShown)}{more}"
  -- the exact check
  let t : Trace.Matrix n :=
    { levels := c.levels.size
      level := fun p => levelOf.getD p 0
      derived := fun p => (c.items.getD p default).derived == some true
      waived := fun p => (c.items.getD p default).waiver.isSome
      links := links }
  if h : t.check = true then pure ⟨n, t, h, c.levels, c.items⟩
  else throw "trace-matrix: the check does not close (a problem in the checker: please report)"

/-- In words: the numbers of items per level, derived items and waivers. -/
def traceAdvice (V : VerifiedTrace) : String :=
  let per := V.names.toList.map fun l => s!"{(V.items.filter (·.level == l)).size} {l}"
  let derived := (V.items.filter (·.derived == some true)).size
  let waived := (V.items.filter (·.waiver.isSome)).size
  s!"{", ".intercalate per}; {derived} derived, {waived} waived"

/-- `verifyTrace` of a certificate's JSON value. -/
def verifyTraceOfJson (j : Json) : Except String VerifiedTrace := do
  let c ← fromJson? (α := TraceMatrixLit) j
  verifyTrace c

/-- Parse a JSON string and `verifyTrace` it. -/
def verifyTraceJson (s : String) : Except String VerifiedTrace := do
  let j ← Json.parse s
  verifyTraceOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeTraceMatrix

open Englib.Run Englib.Cert

/-- Checks `trace-matrix` certificates. -/
def checkTrace : KindCheck := .json fun j => do
  let V ← verifyTraceOfJson j
  pure ("traced", s!"  ({traceAdvice V}; ",
    ["each link is true: the item below implements or verifies the one above",
      "the items are the right ones and none is missing from the levels",
      "derived items were assessed for their effect on safety, and waivers were reviewed"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "trace-matrix", check := checkTrace }]

end Englib.Cert.Kinds.PracticeTraceMatrix
