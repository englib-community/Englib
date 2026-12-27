/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Std.Data.HashMap.Basic
public import Englib.Cert.Basic
public import Englib.Practice.Requirements

/-!
# Requirements certificates (JSON)

A `requirements` certificate claims that every requirement of a system is shown by passing
evidence, or split into requirements that are, at every level.

```json
{ "kind": "requirements",
  "requirements": [
    { "id": "R1", "text": "The rover weighs at most 200 kg",
      "evidence": [ { "method": "certificate", "ref": "valid_budget_rover.json" } ] },
    { "id": "R2", "text": "The rover survives the drop test",
      "evidence": [ { "method": "test", "ref": "T-12", "status": "passed" } ] },
    { "id": "R2.1", "parent": "R2", "text": "…" } ] }
```

Evidence `method`: `certificate` (an Englib certificate file, path relative to this file; it
is checked too), or `test`, `analysis`, `inspection`, `demonstration` with a `status`:
`passed`, `failed` or `open`. A failed piece of evidence refuses the certificate. Evidence
other than certificates is listed under "evidence still needed": Englib cannot check it.

## Main definitions

* `Cert.RequirementsLit`, `Cert.VerifiedRequirements`, `Cert.verifyRequirements`.
* `Cert.requirementCertificates`: the certificate files a requirements file points to.

## Main statements

* `Cert.VerifiedRequirements.traced`: every requirement leads down to passing evidence.

## Tags

certificate, JSON, requirements, traceability, verification
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One piece of evidence (raw). -/
structure EvidenceLit where
  /-- `certificate`, `test`, `analysis`, `inspection` or `demonstration`. -/
  method : String
  /-- The certificate file, or the reference of the test, report or record. -/
  ref : String
  /-- `passed`, `failed` or `open` (not for certificates: they are checked). -/
  status : Option String := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- One requirement (raw). -/
structure RequirementLit where
  /-- Its identifier, unique. -/
  id : String
  /-- What it requires, in words. -/
  text : String
  /-- The requirement it is split from, if any (listed before it). -/
  parent : Option String := none
  /-- Its evidence, if any. -/
  evidence : Option (Array EvidenceLit) := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure RequirementsLit where
  /-- Must be `"requirements"`. -/
  kind : String
  /-- The requirements, each parent before the requirements split from it. -/
  requirements : Array RequirementLit
  deriving FromJson, ToJson, Repr

/-- A verified requirements certificate. -/
structure VerifiedRequirements where
  /-- Number of requirements. -/
  n : Nat
  /-- Their identifiers. -/
  ids : Fin n → String
  /-- The tree, with which requirements have passing evidence. -/
  data : Requirements.Tree n
  /-- **Proof** of the check. -/
  ok : data.Check
  /-- Evidence Englib could not check (tests, analyses, …), in words. -/
  unchecked : List String
  /-- Certificates checked as evidence. -/
  certificates : Nat

/-- **Every requirement leads down to passing evidence**: itself, or a requirement split from it
at any depth. -/
theorem VerifiedRequirements.traced (V : VerifiedRequirements) (i : Fin V.n) :
    ∃ j, V.data.Below i j ∧ V.data.shown j = true :=
  Requirements.Tree.reaches_evidence V.ok i

/-- The methods of evidence other than certificates. -/
def evidenceMethods : List String := ["test", "analysis", "inspection", "demonstration"]

/-- How many gaps a refusal lists at most. -/
def requirementsShown : Nat := 5

/-- The certificate files a requirements certificate points to (to be checked first). -/
def requirementCertificates (c : RequirementsLit) : List String :=
  c.requirements.toList.flatMap fun r =>
    (r.evidence.getD #[]).toList.filterMap fun e =>
      if e.method == "certificate" then some e.ref else none

/-- Validate a raw `requirements` certificate. `certs` gives, for each certificate file it
points to, the result of checking it: `none` if it passes, the reason otherwise. -/
def verifyRequirements (c : RequirementsLit) (certs : String → Option String) :
    Except String VerifiedRequirements := do
  unless c.kind = "requirements" do
    throw s!"kind: expected \"requirements\", got \"{c.kind}\""
  let n := c.requirements.size
  if n = 0 then throw "requirements: none given"
  let mut index : Std.HashMap String Nat := {}
  let mut par : Array (Option Nat) := #[]
  let mut shown : Array Bool := #[]
  let mut unchecked : Array String := #[]
  let mut nCerts := 0
  for r in c.requirements, k in [0:n] do
    if index.contains r.id then throw s!"requirements[{k}]: the id \"{r.id}\" is used twice"
    match r.parent with
    | none => par := par.push none
    | some p => match index.get? p with
      | some q => par := par.push (some q)
      | none =>
        if c.requirements.any (·.id == p) then
          throw s!"{r.id}: the requirement \"{p}\" it is split from must come before it"
        else throw s!"{r.id}: there is no requirement \"{p}\" to split it from"
    index := index.insert r.id k
    let mut ok := false
    for e in r.evidence.getD #[] do
      if e.method == "certificate" then
        match certs e.ref with
        | none => ok := true; nCerts := nCerts + 1
        | some why => throw s!"{r.id}: its certificate {e.ref} fails: {why}"
      else if evidenceMethods.contains e.method then
        match e.status with
        | some "passed" => ok := true; unchecked := unchecked.push s!"{e.method} {e.ref} ({r.id})"
        | some "failed" => throw s!"{r.id}: its {e.method} {e.ref} failed"
        | some "open" => pure ()
        | some s => throw s!"{r.id}: {e.method} {e.ref}: the status \"{s}\" is not one of \
            passed, failed, open"
        | none => throw s!"{r.id}: {e.method} {e.ref}: give its status (passed, failed, open)"
      else throw s!"{r.id}: \"{e.method}\" is not a method of evidence (certificate, test, \
        analysis, inspection, demonstration)"
    shown := shown.push ok
  -- the gaps: requirements neither shown nor split
  let mut split := Array.replicate n false
  for k in [0:n] do
    if let some p := par.getD k none then split := split.set! p true
  let mut gaps : Array String := #[]
  for r in c.requirements, k in [0:n] do
    unless shown.getD k false || split.getD k false do
      let opens := (r.evidence.getD #[]).filter (·.status == some "open")
      let why := if opens.isEmpty then "no evidence" else
        s!"its {", ".intercalate (opens.toList.map fun e => s!"{e.method} {e.ref}")} \
          is still open"
      gaps := gaps.push s!"{r.id} \"{r.text}\" ({why})"
  unless gaps.isEmpty do
    let more := if gaps.size > requirementsShown then
      s!" (and {gaps.size - requirementsShown} more)" else ""
    throw s!"{gaps.size} of {n} requirements are not shown yet: \
      {"; ".intercalate (gaps.toList.take requirementsShown)}{more}"
  let parent : Fin n → Option (Fin n) := fun i =>
    match par.getD i none with
    | some p => if h : p < n then some ⟨p, h⟩ else none
    | none => none
  let t : Requirements.Tree n := ⟨parent, fun i => shown.getD i false⟩
  if h : t.check = true then
    pure ⟨n, fun i => (c.requirements.getD i default).id, t, (t.check_iff).1 h,
      unchecked.toList, nCerts⟩
  else throw "requirements: the tracing does not close (a problem in the checker: please report)"

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeRequirements

open Englib.Run Englib.Cert

/-- Checks `requirements` certificates: the certificates they point to first, then the tracing. -/
def checkRequirements : KindCheck := .referring fun contents =>
  let lit := Json.parse contents >>= fromJson? (α := RequirementsLit)
  ((lit.toOption.map requirementCertificates).getD [], fun certs report => do
    match lit >>= fun c => verifyRequirements c certs with
    | .ok V =>
      let ev := V.unchecked
      report true [("kind", "requirements"), ("verdict", "traced"), ("evidenceNeeded", toJson ev)]
        s!"  ({V.n} requirements, each shown or split; Englib certificates checked: \
          {V.certificates}; evidence still needed: {ev})"
    | .error e =>
      report false [("kind", "requirements"), ("error", e)] s!": {e}")

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "requirements", check := checkRequirements }]

end Englib.Cert.Kinds.PracticeRequirements
