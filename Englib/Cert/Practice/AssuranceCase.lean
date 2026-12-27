/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Std.Data.HashMap.Basic
public import Englib.Cert.Practice.Requirements
public import Englib.Practice.AssuranceCase

/-!
# Assurance-case certificates (JSON)

An `assurance-case` certificate gives an argument in the Goal Structuring Notation (GSN
Community Standard, Version 3, SCSC-141C, May 2021) and claims that its links are those the
standard permits, that no goal supports itself, and that every goal and strategy is supported,
down every line of the argument, by a solution whose evidence passes.

```json
{ "kind": "assurance-case",
  "elements": [
    { "id": "G1", "type": "goal", "text": "The pump controller is acceptably safe",
      "supportedBy": ["S1"], "inContextOf": ["C1"] },
    { "id": "C1", "type": "context", "text": "Hazard log HL-4" },
    { "id": "S1", "type": "strategy", "text": "Argument over each hazard",
      "supportedBy": ["G2"] },
    { "id": "G2", "type": "goal", "text": "The tank never overflows",
      "supportedBy": ["Sn1"] },
    { "id": "Sn1", "type": "solution", "text": "Reachability check of the controller",
      "evidence": [ { "method": "certificate", "ref": "valid_state_machine_tank.json" } ] } ] }
```

Element `type`: `goal`, `strategy`, `solution`, `context`, `assumption`, `justification`.
`undeveloped: true` marks a goal or a strategy the argument has not developed yet (Table 1:2-1).
A solution's `evidence` is as in a `requirements` certificate: an Englib certificate (checked
too), or a test, analysis, inspection or demonstration with its status.

## Main definitions

* `Cert.AssuranceCaseLit`, `Cert.VerifiedAssuranceCase`, `Cert.verifyAssuranceCase`.
* `Cert.assuranceCaseCertificates`: the certificate files an assurance case points to.

## Main statements

* `Cert.VerifiedAssuranceCase.supported`: every goal and strategy leads down to passing evidence.
* `Cert.VerifiedAssuranceCase.lines_end_in_evidence`: every line of the argument ends at passing
  evidence.
* `Cert.VerifiedAssuranceCase.acyclic`: no element supports itself.

## Tags

certificate, JSON, assurance case, GSN, argument, evidence
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One element of the argument (raw). -/
structure GsnElementLit where
  /-- Its identifier, unique in the argument. -/
  id : String
  /-- `goal`, `strategy`, `solution`, `context`, `assumption` or `justification`. -/
  type : String
  /-- Its statement. -/
  text : String
  /-- The elements it is supported by (SupportedBy). -/
  supportedBy : Option (Array String) := none
  /-- The elements it is in the context of (InContextOf). -/
  inContextOf : Option (Array String) := none
  /-- Whether it is a goal or a strategy not developed yet. -/
  undeveloped : Option Bool := none
  /-- The evidence a solution refers to. -/
  evidence : Option (Array EvidenceLit) := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure AssuranceCaseLit where
  /-- Must be `"assurance-case"`. -/
  kind : String
  /-- A name for the argument, if any. -/
  name : Option String := none
  /-- The elements, in any order. -/
  elements : Array GsnElementLit
  deriving FromJson, ToJson, Repr

/-- A verified assurance case. -/
structure VerifiedAssuranceCase where
  /-- The argument, with ranks computed by the checker. -/
  c : AssuranceCase.Case
  /-- **Proof** of the check. -/
  ok : c.check = true
  /-- The identifiers of the elements. -/
  ids : Array String
  /-- The goals no element is supported by (the top claims). -/
  tops : List String
  /-- Evidence Englib could not check (tests, analyses, …), in words. -/
  unchecked : List String
  /-- Certificates checked as evidence. -/
  certificates : Nat

/-- **Every goal and strategy leads down to passing evidence**: a chain of SupportedBy links
reaches a solution whose evidence passes. -/
theorem VerifiedAssuranceCase.supported (V : VerifiedAssuranceCase) {i : Nat} (hi : i < V.c.n)
    (hk : (V.c.kindAt i).argues = true) :
    ∃ j, V.c.Supports i j ∧ V.c.kindAt j = .solution ∧ V.c.shownAt j = true := by
  obtain ⟨j, hj | hj, hs⟩ := AssuranceCase.Case.reaches_evidence V.ok hi (Or.inl hk)
  · subst hj; rw [hs.1] at hk; cases hk
  · exact ⟨j, hj, hs⟩

/-- **Every line of the argument ends at passing evidence**: an element that a chain of
SupportedBy links reaches and that is supported by nothing is a solution whose evidence
passes. -/
theorem VerifiedAssuranceCase.lines_end_in_evidence (V : VerifiedAssuranceCase) {i j : Nat}
    (hi : i < V.c.n) (hs : V.c.Supports i j) (hend : V.c.below j = []) :
    V.c.kindAt j = .solution ∧ V.c.shownAt j = true :=
  AssuranceCase.Case.ends_in_evidence V.ok hi hs hend

/-- **No element supports itself**, directly or not (GSN clause 1:2.2.2). -/
theorem VerifiedAssuranceCase.acyclic (V : VerifiedAssuranceCase) {i : Nat} (hi : i < V.c.n) :
    ¬ V.c.Supports i i :=
  AssuranceCase.Case.no_self_support V.ok hi

/-- How many gaps a refusal lists at most. -/
def assuranceShown : Nat := 5

/-- The certificate files an assurance case points to (to be checked first). -/
def assuranceCaseCertificates (c : AssuranceCaseLit) : List String :=
  c.elements.toList.flatMap fun e =>
    (e.evidence.getD #[]).toList.filterMap fun v =>
      if v.method == "certificate" then some v.ref else none

/-- The element of a `type` field. -/
def gsnElement : String → Option AssuranceCase.Element
  | "goal" => some .goal
  | "strategy" => some .strategy
  | "solution" => some .solution
  | "context" => some .context
  | "assumption" => some .assumption
  | "justification" => some .justification
  | _ => none

/-- The name of an element kind, with its article. -/
def gsnName : AssuranceCase.Element → String
  | .goal => "a goal"
  | .strategy => "a strategy"
  | .solution => "a solution"
  | .context => "a context"
  | .assumption => "an assumption"
  | .justification => "a justification"

/-- Ranks that fall along every SupportedBy link (each element after the ones it is supported
by, Kahn's algorithm), or a cycle of SupportedBy links, as indices. Linear in the links. -/
def gsnRanks (sup : Array (List Nat)) : Except (List Nat) (Array Nat) := Id.run do
  let n := sup.size
  let mut above : Array (List Nat) := Array.replicate n []
  let mut left : Array Nat := Array.replicate n 0
  for i in [0:n] do
    let l := sup.getD i []
    left := left.set! i l.length
    for j in l do above := above.modify j (i :: ·)
  let mut queue : Array Nat := #[]
  for i in [0:n] do
    if left.getD i 0 == 0 then queue := queue.push i
  let mut rank : Array Nat := Array.replicate n 0
  let mut k := 0
  while k < queue.size do
    let j := queue.getD k 0
    rank := rank.set! j k
    k := k + 1
    for i in above.getD j [] do
      left := left.modify i (· - 1)
      if left.getD i 0 == 0 then queue := queue.push i
  if queue.size == n then return .ok rank
  -- a cycle: from an element left, follow links to elements left until one comes back
  let mut done : Array Bool := Array.replicate n false
  for j in queue do done := done.set! j true
  let mut i := ((List.range n).find? (!done.getD · false)).getD 0
  let mut seen : Array (Option Nat) := Array.replicate n none
  let mut path : Array Nat := #[]
  for _ in [0:n + 1] do
    match seen.getD i none with
    | some p => return .error ((path.extract p path.size).toList ++ [i])
    | none =>
      seen := seen.set! i (some path.size)
      path := path.push i
      i := ((sup.getD i []).find? (!done.getD · false)).getD i
  return .error path.toList

/-- Validate a raw `assurance-case` certificate. `certs` gives, for each certificate file it
points to, the result of checking it: `none` if it passes, the reason otherwise. -/
def verifyAssuranceCase (c : AssuranceCaseLit) (certs : String → Option String) :
    Except String VerifiedAssuranceCase := do
  unless c.kind = "assurance-case" do
    throw s!"kind: expected \"assurance-case\", got \"{c.kind}\""
  let n := c.elements.size
  if n = 0 then throw "elements: none given"
  let mut index : Std.HashMap String Nat := {}
  let mut kinds : Array AssuranceCase.Element := #[]
  for e in c.elements, k in [0:n] do
    if index.contains e.id then
      throw s!"elements[{k}]: the id \"{e.id}\" is used twice (an identifier identifies one \
        element, GSN clause 1:2.1.2)"
    index := index.insert e.id k
    match gsnElement e.type with
    | some t => kinds := kinds.push t
    | none => throw s!"{e.id}: \"{e.type}\" is not a GSN element (goal, strategy, solution, \
        context, assumption, justification)"
    if e.text.trimAscii.isEmpty then throw s!"{e.id}: give its statement (text)"
  let kindOf := fun i => kinds.getD i .context
  let mut sup : Array (List Nat) := #[]
  let mut ctx : Array (List Nat) := #[]
  let mut shown : Array Bool := #[]
  let mut unchecked : Array String := #[]
  let mut nCerts := 0
  let mut gaps : Array String := #[]
  let mut target : Array Bool := Array.replicate n false
  for e in c.elements, k in [0:n] do
    let t := kindOf k
    let mut s : List Nat := []
    for r in (e.supportedBy.getD #[]).reverse do
      let some j := index.get? r | throw s!"{e.id}: there is no element \"{r}\" to be supported by"
      unless t.supports (kindOf j) do
        throw s!"{e.id} is supported by {r}: {gsnName t} cannot be supported by \
          {gsnName (kindOf j)} (GSN Table 1:2-2 permits goal to goal, strategy or solution, \
          and strategy to goal)"
      s := j :: s
      target := target.set! j true
    let mut x : List Nat := []
    for r in (e.inContextOf.getD #[]).reverse do
      let some j := index.get? r | throw s!"{e.id}: there is no element \"{r}\" to be in the \
        context of"
      unless t.inContext (kindOf j) do
        throw s!"{e.id} is in the context of {r}: {gsnName t} cannot be in the context of \
          {gsnName (kindOf j)} (GSN Table 1:2-2 permits a goal or a strategy in the context of \
          a context, an assumption or a justification)"
      x := j :: x
    sup := sup.push s
    ctx := ctx.push x
    let undev := e.undeveloped.getD false
    if undev && !t.argues then
      throw s!"{e.id}: only a goal or a strategy can be undeveloped (GSN Table 1:2-1)"
    if undev && !s.isEmpty then
      throw s!"{e.id}: it is marked undeveloped but is supported by {", ".intercalate
        (e.supportedBy.getD #[]).toList}"
    let ev := e.evidence.getD #[]
    if t != .solution && !ev.isEmpty then
      throw s!"{e.id}: only a solution refers to evidence ({gsnName t} is supported by \
        other elements)"
    let mut ok := false
    for v in ev do
      if v.method == "certificate" then
        match certs v.ref with
        | none => ok := true; nCerts := nCerts + 1
        | some why => throw s!"{e.id}: its certificate {v.ref} fails: {why}"
      else if evidenceMethods.contains v.method then
        match v.status with
        | some "passed" =>
          ok := true; unchecked := unchecked.push s!"{v.method} {v.ref} ({e.id})"
        | some "failed" => throw s!"{e.id}: its {v.method} {v.ref} failed"
        | some "open" => pure ()
        | some st => throw s!"{e.id}: {v.method} {v.ref}: the status \"{st}\" is not one of \
            passed, failed, open"
        | none => throw s!"{e.id}: {v.method} {v.ref}: give its status (passed, failed, open)"
      else throw s!"{e.id}: \"{v.method}\" is not a method of evidence (certificate, test, \
        analysis, inspection, demonstration)"
    shown := shown.push ok
    if t.argues && s.isEmpty then
      gaps := gaps.push s!"{e.id} \"{e.text}\" ({if undev then "undeveloped" else
        "supported by nothing"})"
    if t == .solution && !ok then
      let opens := ev.filter (·.status == some "open")
      let why := if opens.isEmpty then "no evidence" else
        s!"its {", ".intercalate (opens.toList.map fun v => s!"{v.method} {v.ref}")} \
          is still open"
      gaps := gaps.push s!"{e.id} \"{e.text}\" ({why})"
  let rank ← match gsnRanks sup with
    | .ok r => pure r
    | .error cyc =>
      let names := cyc.map fun i => (c.elements.getD i default).id
      throw s!"{" → ".intercalate names}: these SupportedBy links go round in a circle, so a \
        goal supports itself (GSN clause 1:2.2.2 forbids it)"
  unless gaps.isEmpty do
    let more := if gaps.size > assuranceShown then
      s!" (and {gaps.size - assuranceShown} more)" else ""
    let head := if gaps.size = 1 then "1 element of the argument does not lead" else
      s!"{gaps.size} elements of the argument do not lead"
    throw s!"{head} to passing evidence yet: \
      {"; ".intercalate (gaps.toList.take assuranceShown)}{more}"
  let cs : AssuranceCase.Case := ⟨kinds, sup, ctx, shown, rank⟩
  let tops := (List.range n).filter fun i => kindOf i == .goal && !target.getD i false
  if h : cs.check = true then
    pure ⟨cs, h, c.elements.map (·.id), tops.map fun i => (c.elements.getD i default).id,
      unchecked.toList, nCerts⟩
  else throw "assurance-case: the check does not close (a problem in the checker: please report)"

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeAssuranceCase

open Englib.Run Englib.Cert

/-- Checks `assurance-case` certificates: the certificates they point to first, then the
argument. -/
def checkAssuranceCase : KindCheck := .referring fun contents =>
  let lit := Json.parse contents >>= fromJson? (α := AssuranceCaseLit)
  ((lit.toOption.map assuranceCaseCertificates).getD [], fun certs report => do
    match lit >>= fun c => verifyAssuranceCase c certs with
    | .ok V =>
      let ev := V.unchecked
      let tops := if V.tops.length ≤ assuranceShown then s!"{V.tops}" else
        s!"{V.tops.take assuranceShown} and {V.tops.length - assuranceShown} more"
      report true [("kind", "assurance-case"), ("verdict", "supported"),
        ("evidenceNeeded", toJson ev)]
        s!"  ({V.c.n} elements, top goals {tops}; links as GSN permits, no circular support, \
          every line of the argument ends at passing evidence; Englib certificates checked: \
          {V.certificates}; evidence still needed: {ev})"
    | .error e =>
      report false [("kind", "assurance-case"), ("error", e)] s!": {e}")

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "assurance-case", check := checkAssuranceCase }]

end Englib.Cert.Kinds.PracticeAssuranceCase
