/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Std.Data.HashMap.Basic
public import Englib.Cert.Basic
public import Englib.Practice.McDc.Defs

/-!
# MC/DC certificates (JSON)

An `mcdc-coverage` certificate claims that a set of test vectors reaches unique-cause modified
condition/decision coverage of a Boolean decision: for each condition, two of the tests differ in
that condition and no other, and give different outcomes. The checker evaluates the decision
itself; the certificate says which two tests to compare.

```json
{ "kind": "mcdc-coverage",
  "conditions": ["A", "B"],
  "decision": { "and": ["A", "B"] },
  "tests": [ { "A": true, "B": true }, { "A": false, "B": true }, { "A": true, "B": false } ],
  "pairs": { "A": [0, 1], "B": [0, 2] } }
```

A decision is a condition name, `true` or `false`, `{"not": d}`, `{"and": [d, ...]}`,
`{"or": [d, ...]}` or `{"xor": [d, d]}`.

## Main definitions

* `Cert.McDcLit`, `Cert.VerifiedMcDc`, `Cert.verifyMcDcJson`.

## Main statements

* `Cert.VerifiedMcDc.effect`, `Cert.VerifiedMcDc.values`, `Cert.VerifiedMcDc.outcomes` (in
  `Englib.Cert.Practice.McDc.Meaning`).

## Tags

certificate, JSON, MC/DC, structural coverage, test
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure McDcLit where
  /-- Must be `"mcdc-coverage"`. -/
  kind : String
  /-- The names of the conditions. -/
  conditions : Array String
  /-- The decision (see the module's documentation). -/
  decision : Json
  /-- The test vectors: for each, the value of every condition. -/
  tests : Array Json
  /-- For each condition, the numbers of the two tests of its pair (from 0). -/
  pairs : Json
  deriving FromJson

/-- A verified MC/DC certificate. -/
structure VerifiedMcDc where
  /-- Number of conditions. -/
  n : Nat
  /-- The decision, the tests and the pairs. -/
  data : McDc.Suite n
  /-- **Proof** of the check (`McDc.Suite.check_iff`). -/
  ok : data.check = true
  /-- The names of the conditions, for the report. -/
  names : Array String
  /-- The pairs (test numbers), for the report. -/
  pairsText : Array (Nat × Nat)

/-- The decision as an expression over the conditions `index`. -/
partial def readDecision (n : Nat) (index : Std.HashMap String Nat) :
    Json → Except String (McDc.Expr n)
  | .str s =>
    match index.get? s with
    | some i => if h : i < n then pure (.var ⟨i, h⟩) else throw s!"decision: no condition {s}"
    | none => throw s!"decision: \"{s}\" is not in \"conditions\""
  | .bool b => pure (.const b)
  | .obj o => do
    match o.toArray.toList with
    | [("not", e)] => pure (.not (← readDecision n index e))
    | [("and", .arr es)] => fold .and (.const true) es.toList
    | [("or", .arr es)] => fold .or (.const false) es.toList
    | [("xor", .arr #[a, b])] => pure (.xor (← readDecision n index a) (← readDecision n index b))
    | _ => throw "decision: expected {\"not\": d}, {\"and\": [..]}, {\"or\": [..]} or \
        {\"xor\": [a, b]}"
  | _ => throw "decision: a condition name, a Boolean or an object"
where
  /-- A list of operands joined by `op`, from the left (an empty list is `unit`). -/
  fold (op : McDc.Expr n → McDc.Expr n → McDc.Expr n) (unit : McDc.Expr n) :
      List Json → Except String (McDc.Expr n)
    | [] => pure unit
    | e :: es => do
      let first ← readDecision n index e
      es.foldlM (fun acc x => do pure (op acc (← readDecision n index x))) first

/-- How many problems a refusal lists at most. -/
def mcdcShown : Nat := 5

/-- Validate a raw `mcdc-coverage` certificate. -/
def verifyMcDc (c : McDcLit) : Except String VerifiedMcDc := do
  unless c.kind = "mcdc-coverage" do
    throw s!"kind: expected \"mcdc-coverage\", got \"{c.kind}\""
  let n := c.conditions.size
  let m := c.tests.size
  if n = 0 then throw "conditions: none given"
  let mut index : Std.HashMap String Nat := {}
  for s in c.conditions do
    if index.contains s then throw s!"conditions: \"{s}\" is listed twice"
    index := index.insert s index.size
  let decision ← readDecision n index c.decision
  -- the tests
  let mut rows : Array (Array Bool) := #[]
  for t in c.tests, k in [0:m] do
    let o ← (t.getObj?).mapError fun _ => s!"test {k}: an object of conditions is expected"
    for (name, _) in o.toArray do
      unless index.contains name do throw s!"test {k}: \"{name}\" is not in \"conditions\""
    let mut row : Array Bool := #[]
    for s in c.conditions do
      match o.get? s with
      | some (.bool b) => row := row.push b
      | some _ => throw s!"test {k}: \"{s}\" must be true or false"
      | none => throw s!"test {k}: no value for \"{s}\""
    rows := rows.push row
  -- the pairs
  let po ← c.pairs.getObj?
  for (name, _) in po.toArray do
    unless index.contains name do throw s!"pairs: \"{name}\" is not in \"conditions\""
  let mut pr : Array (Nat × Nat) := #[]
  for s in c.conditions do
    match po.get? s with
    | some (.arr #[a, b]) =>
      let i ← a.getNat?
      let j ← b.getNat?
      if i < m && j < m then pr := pr.push (i, j)
      else throw s!"pairs: \"{s}\": a test number is not below {m}"
    | some _ => throw s!"pairs: \"{s}\" must be two test numbers"
    | none => throw s!"pairs: no pair for \"{s}\""
  -- the exact check
  let t : McDc.Suite n :=
    { count := m
      decision := decision
      test := fun k d => (rows.getD k #[]).getD d false
      pair := fun d => pr.getD d (0, 0) }
  -- the problems, one per condition, in the order of the conditions
  let mut bad : Array String := #[]
  for s in c.conditions, d in [0:n] do
    let (i, j) := pr.getD d (0, 0)
    let ri := rows.getD i #[]
    let rj := rows.getD j #[]
    let differ := (List.range n).filter fun e => ri.getD e false != rj.getD e false
    let yi := decision.eval (fun e => ri.getD e false)
    let yj := decision.eval (fun e => rj.getD e false)
    if differ != [d] then
      let others := differ.filter (· != d)
      if others.isEmpty then
        bad := bad.push s!"\"{s}\": tests {i} and {j} do not differ in it"
      else
        bad := bad.push s!"\"{s}\": tests {i} and {j} also differ in \
          {", ".intercalate (others.map fun e => s!"\"{c.conditions.getD e ""}\"")}"
    else if yi == yj then
      bad := bad.push s!"\"{s}\": tests {i} and {j} give the same outcome ({yi})"
  unless bad.isEmpty do
    let more := if bad.size > mcdcShown then s!" (and {bad.size - mcdcShown} more)" else ""
    throw s!"{bad.size} condition{if bad.size = 1 then "" else "s"} without an independence \
      pair: {"; ".intercalate (bad.toList.take mcdcShown)}{more}"
  if h : t.check = true then pure ⟨n, t, h, c.conditions, pr⟩
  else throw "mcdc-coverage: the check does not close (a problem in the checker: please report)"

/-- In words: the number of conditions and tests, and the pair of each condition. -/
def mcdcAdvice (V : VerifiedMcDc) : String :=
  let pairs := (V.names.toList.zip V.pairsText.toList).map fun (s, (i, j)) =>
    s!"{s}: tests {i} and {j}"
  s!"{V.n} condition{if V.n = 1 then "" else "s"}, {V.data.count} tests; {"; ".intercalate pairs}"

/-- `verifyMcDc` of a certificate's JSON value. -/
def verifyMcDcOfJson (j : Json) : Except String VerifiedMcDc := do
  let c ← fromJson? (α := McDcLit) j
  verifyMcDc c

/-- Parse a JSON string and `verifyMcDc` it. -/
def verifyMcDcJson (s : String) : Except String VerifiedMcDc := do
  let j ← Json.parse s
  verifyMcDcOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeMcDc

open Englib.Run Englib.Cert

/-- Checks `mcdc-coverage` certificates. -/
def checkMcDc : KindCheck := .json fun j => do
  let V ← verifyMcDcOfJson j
  pure ("mcdc", s!"  ({mcdcAdvice V}; ",
    ["the decision is the one in the code, as it is compiled (short circuits, occurrences)",
      "the tests were run, and passed, with these values",
      "other structural coverage (statements, entry and exit points) is shown separately"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "mcdc-coverage", check := checkMcDc }]

end Englib.Cert.Kinds.PracticeMcDc
