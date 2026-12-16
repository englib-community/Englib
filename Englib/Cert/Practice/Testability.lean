/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Std.Data.HashMap.Basic
public import Englib.Cert.Basic
public import Englib.Practice.Testability

/-!
# Testability certificates (JSON)

A `testability` certificate claims that every fault on its list is seen by at least one test.

```json
{ "kind": "testability",
  "faults": ["sensor stuck", "wire cut", "memory error"],
  "tests": [ { "name": "start-up self-test", "sees": ["memory error", "sensor stuck"] },
             { "name": "current monitor", "sees": ["wire cut"] } ] }
```

## Main definitions

* `Cert.TestabilityLit`, `Cert.VerifiedTestability`, `Cert.verifyTestabilityJson`.

## Main statements

* `Cert.VerifiedTestability.seen`: every fault is seen by some test.

## Implementation notes

The report also lists faults that no test tells apart (the same tests see them): a failed test
then does not say which of them happened. That part is advice, computed but not proved.

## Tags

certificate, JSON, testability, fault coverage, diagnostics
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One test (raw). -/
structure TestLit where
  /-- Its name. -/
  name : String
  /-- The faults it sees. -/
  sees : Array String
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure TestabilityLit where
  /-- Must be `"testability"`. -/
  kind : String
  /-- The faults to find. -/
  faults : Array String
  /-- The tests. -/
  tests : Array TestLit
  /-- Refuse unless every two faults are told apart by some test. -/
  isolate : Option Bool := none
  deriving FromJson, ToJson, Repr

/-- The pointers that prove every two faults are told apart. -/
structure Apart {n : ℕ} (t : Testability.Table n) where
  /-- The tests that see each fault, in increasing order. -/
  sig : Fin n → Array ℕ
  /-- Where test `k` is in the list of the `j`-th fault it sees. -/
  ptr : ℕ → ℕ → ℕ
  /-- Where fault `f` is in the `i`-th test of its list. -/
  back : Fin n → ℕ → ℕ
  /-- The faults in an order of growing codes. -/
  ord : Fin n → Fin n
  /-- Each fault's place in that order. -/
  pos : Fin n → Fin n
  /-- **Proof** of the check. -/
  ok : t.ApartCheck sig ptr back ord pos

/-- A verified testability certificate. -/
structure VerifiedTestability where
  /-- Number of faults. -/
  n : ℕ
  /-- The table. -/
  data : Testability.Table n
  /-- **Proof** of the check. -/
  ok : data.Check
  /-- Groups of faults no test tells apart, in words (advice). -/
  alike : List String
  /-- The proof that every two faults are told apart, when they are. -/
  apart : Option (Apart data)

/-- **Every fault is seen by some test.** -/
theorem VerifiedTestability.seen (V : VerifiedTestability) (f : Fin V.n) :
    ∃ (k : ℕ) (s : Array (Fin V.n)), V.data.tests[k]? = some s ∧ f ∈ s :=
  Testability.Table.seen V.ok f

/-- **When `apart` holds, every two faults are told apart: some test sees one and not the
other.** -/
theorem VerifiedTestability.told_apart (V : VerifiedTestability) {a : Apart V.data}
    (_ : V.apart = some a) {f g : Fin V.n} (hfg : f ≠ g) :
    ∃ k, ¬ (V.data.Sees k f ↔ V.data.Sees k g) :=
  Testability.Table.told_apart a.ok hfg

/-- How many faults or groups a message lists at most. -/
def testShown : ℕ := 5

/-- Validate a raw `testability` certificate. -/
def verifyTestability (c : TestabilityLit) : Except String VerifiedTestability := do
  unless c.kind = "testability" do throw s!"kind: expected \"testability\", got \"{c.kind}\""
  let n := c.faults.size
  if hn : n = 0 then throw "faults: none given"
  else
  let mut index : Std.HashMap String ℕ := {}
  for f in c.faults do
    if index.contains f then throw s!"faults: \"{f}\" is listed twice"
    index := index.insert f index.size
  let toFin (i : ℕ) : Fin n := if h : i < n then ⟨i, h⟩ else ⟨0, Nat.pos_of_ne_zero hn⟩
  -- the tests as fault numbers, a witness for each fault, and the tests that see each fault
  let mut tests : Array (Array (Fin n)) := #[]
  let mut wit : Array (Option (ℕ × ℕ)) := Array.replicate n none
  let mut sig : Array (Array ℕ) := Array.replicate n #[]
  -- pointers both ways between the tests and each fault's list of tests
  let mut ptrA : Array (Array ℕ) := #[]
  let mut backA : Array (Array ℕ) := Array.replicate n #[]
  for t in c.tests, k in [0:c.tests.size] do
    let mut row : Array (Fin n) := #[]
    let mut prow : Array ℕ := #[]
    for f in t.sees do
      let some i := index.get? f
        | throw s!"test \"{t.name}\": there is no fault \"{f}\" in \"faults\""
      if (wit.getD i none).isNone then wit := wit.set! i (some (k, row.size))
      if (sig.getD i #[]).back? != some k then
        sig := sig.modify i (·.push k)
        backA := backA.modify i (·.push row.size)
      prow := prow.push ((sig.getD i #[]).size - 1)
      row := row.push (toFin i)
    tests := tests.push row
    ptrA := ptrA.push prow
  let unseen := (List.range n).filter fun i => (wit.getD i none).isNone
  unless unseen.isEmpty do
    let names := unseen.map fun i => s!"\"{c.faults.getD i ""}\""
    let more := if unseen.length > testShown then s!" (and {unseen.length - testShown} more)"
      else ""
    throw s!"{unseen.length} of {n} faults are seen by no test: \
      {", ".intercalate (names.take testShown)}{more}. Fix: add a test that sees each, or \
      extend an existing one"
  let data : Testability.Table n := ⟨tests, fun i => (wit.getD i none).getD (0, 0)⟩
  -- faults no test tells apart: the same tests see them
  let mut groups : Std.HashMap (List ℕ) (Array String) := {}
  for i in [0:n] do
    let key := (sig.getD i #[]).toList
    groups := groups.insert key ((groups.getD key #[]).push (c.faults.getD i ""))
  let alike := (groups.toList.filter (·.2.size > 1)).map fun (_, fs) =>
    " and ".intercalate (fs.toList.map fun f => s!"\"{f}\"")
  -- every two faults told apart: the codes of their lists of tests, sorted, strictly grow
  let code (i : ℕ) : ℕ := Testability.Table.code (sig.getD i #[]).toList
  let sorted := ((List.range n).mergeSort fun a b => decide (code a ≤ code b)).toArray
  let posA := (List.range n).foldl (fun acc j => acc.set! (sorted.getD j 0) j)
    (Array.replicate n 0)
  let sigF : Fin n → Array ℕ := fun i => sig.getD i #[]
  let ptr : ℕ → ℕ → ℕ := fun k j => (ptrA.getD k #[]).getD j 0
  let back : Fin n → ℕ → ℕ := fun i j => (backA.getD i #[]).getD j 0
  let ord : Fin n → Fin n := fun j => toFin (sorted.getD j 0)
  let pos : Fin n → Fin n := fun i => toFin (posA.getD i 0)
  let apart : Option (Apart data) :=
    if ha : data.apartB sigF ptr back ord pos = true then
      some ⟨sigF, ptr, back, ord, pos, Testability.Table.apartCheck_of_apartB ha⟩
    else none
  if c.isolate == some true && apart.isNone then
    let more := if alike.length > testShown then s!" (and {alike.length - testShown} more)"
      else ""
    throw s!"some faults cannot be told apart: the same tests see them, so a failed test \
      cannot say which one it is: {"; ".intercalate (alike.take testShown)}{more}. Fix: add \
      a test that sees one of each group and not the others"
  if h : data.Check then pure ⟨n, data, h, alike, apart⟩
  else throw "testability: the check does not close (a problem in the checker: please report)"

/-- The report: how many faults, and those no test tells apart. -/
def testabilityAdvice (V : VerifiedTestability) (tests : ℕ) : String :=
  let alike := if V.apart.isSome then "every two faults are told apart: some test sees one \
      and not the other (proved)" else if V.alike.isEmpty then "every fault has its own set \
      of tests (a failed test points to one fault)" else
    s!"faults no test tells apart: {"; ".intercalate (V.alike.take testShown)}"
  s!"{V.n} faults, {tests} tests, every fault seen by some test; {alike}"

/-- Parse a JSON string and `verifyTestability` it. -/
def verifyTestabilityJson (s : String) : Except String VerifiedTestability := do
  let j ← Json.parse s
  let c ← fromJson? (α := TestabilityLit) j
  verifyTestability c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeTestability

open Englib.Run Englib.Cert

/-- Checks `testability` certificates. -/
def checkTestability : KindCheck := .simple fun contents => do
  let V ← verifyTestabilityJson contents
  let nTests := ((Json.parse contents).toOption.bind fun j =>
    (j.getObjValAs? (Array Json) "tests").toOption).map (·.size) |>.getD 0
  pure ("every-fault-seen", s!"  ({testabilityAdvice V nTests}; ",
    ["each test sees the faults listed for it (for example, shown by injecting each fault)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "testability", check := checkTestability }]

end Englib.Cert.Kinds.PracticeTestability
