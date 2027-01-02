/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Optimization.Conflict

/-!
# Hypothesis test certificates (JSON)

A `hypothesis-test` certificate: `unknowns` and `rows` as for `linear-range`, the names of the
rows that are `hypotheses` (a square corner, a straight wall, equal thicknesses, each within a
tolerance), and one test for each. A hypothesis is judged against the other rows, the measures:

* **rejected**: multipliers of measures force its expression beyond its tolerance, and a point
  meets all the measures (they agree among themselves);
* **consistent**: a point meets all the measures and the hypothesis;

and optionally, how far it could be wrong without this showing:

* `detect`: multipliers of measures that add up to its expression. Whatever the readings, a
  departure from the tolerance larger than `Σ |yᵢ| wᵢ` (the `wᵢ` being the widths of the limits
  of the measures) leads to a rejection;
* `blind`: a direction in which the unknowns can move without changing any measure, while the
  expression changes: then no departure can ever show.

```json
{ "kind": "hypothesis-test", "unknowns": ["a", "b"],
  "rows": [ { "name": "a", "terms": [[0, 1]], "low": 995, "high": 1005 },
            { "name": "b", "terms": [[1, 1]], "low": 1015, "high": 1025 },
            { "name": "equal", "terms": [[1, 1], [0, -1]], "low": -2, "high": 2 } ],
  "hypotheses": ["equal"],
  "tests": [ { "hypothesis": "equal",
      "rejected": { "using": [[1, 1], [0, -1]], "point": [[0, 1000], [1, 1020]] },
      "detect": [[1, 1], [0, -1]] } ] }
```

## Main definitions

* `Cert.HypothesisTestLit`, `Cert.VerifiedHypothesisTest`, `Cert.verifyHypothesisTestJson`.

## Main statements

In `Englib.Cert.Core.Optimization.Hypothesis.Meaning`:

* `Cert.VerifiedHypothesisTest.rejected_sound`: **where the measures used are met, a rejected
  hypothesis is false**.
* `Cert.VerifiedHypothesisTest.blind_sound`: **a blind hypothesis can be off by any amount with
  the same measures**.

## Implementation notes

Each test is a few sparse sums, and one pass over the rows for its point or direction.

## Tags

certificate, JSON, hypothesis, survey, detectability, observability
-/

@[expose] public section

open Englib.Run Englib.LinearRange

namespace Englib.Cert

/-- The proof that a hypothesis is rejected. -/
structure HypothesisRejectionLit where
  /-- Multipliers of measures that add up to the expression of the hypothesis, as `[row, y]`. -/
  «using» : Array (Nat × RatLit)
  /-- A point that meets every measure, as `[unknown, value]`. -/
  point : Array (Nat × RatLit)
  deriving FromJson, ToJson, Repr

/-- The proof that a hypothesis is consistent with the measures. -/
structure HypothesisPointLit where
  /-- A point that meets every measure and the hypothesis. -/
  point : Array (Nat × RatLit)
  deriving FromJson, ToJson, Repr

/-- One test. -/
structure HypothesisLit where
  /-- The name of the row tested. -/
  hypothesis : String
  /-- The proof of rejection. -/
  rejected : Option HypothesisRejectionLit := none
  /-- Or of consistency. -/
  consistent : Option HypothesisPointLit := none
  /-- Multipliers that bound the departure that can pass unseen. -/
  detect : Option (Array (Nat × RatLit)) := none
  /-- Or a direction of the unknowns that no measure sees. -/
  blind : Option (Array (Nat × RatLit)) := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure HypothesisTestLit where
  /-- Must be `"hypothesis-test"`. -/
  kind : String
  /-- The names of the unknowns. -/
  unknowns : Array String
  /-- The measures and the hypotheses. -/
  rows : Array LinearRowLit
  /-- The names of the rows that are hypotheses. -/
  hypotheses : Array String
  /-- The tests. -/
  tests : Array HypothesisLit
  deriving FromJson, ToJson, Repr

/-- A test, read. -/
structure Hypothesis where
  /-- The row tested. -/
  row : Nat
  /-- Its limits. -/
  tested : Row
  /-- The multipliers of a rejection, and `none` for a consistency. -/
  rejection : Option (List (Nat × Rat))
  /-- The point. -/
  point : Std.HashMap Nat Rat
  /-- The multipliers that bound the unseen departure. -/
  detect : Option (List (Nat × Rat))
  /-- The direction that no measure sees. -/
  blind : Option (Std.HashMap Nat Rat)

/-- Whether none of the multipliers uses a hypothesis. -/
def usesMeasures (supposed : Std.HashSet Nat) (l : List (Nat × Rat)) : Bool :=
  l.all fun p => !supposed.contains p.1

/-- The least and greatest value that the multipliers force on `c`, when their rows allow it. -/
def forced (rows : Array Row) (c : Terms) (l : List (Nat × Rat)) : Option Rat × Option Rat :=
  let low := match combine rows l with
    | some (ts, s) => if cancels (ts ++ negate c) then some s else none
    | none => none
  let high := match combine rows (negate l) with
    | some (ts, s) => if cancels (ts ++ c) then some (-s) else none
    | none => none
  (low, high)

/-- Whether the multipliers force the expression of `r` beyond its limits. -/
def refutes (rows : Array Row) (r : Row) (l : List (Nat × Rat)) : Bool :=
  (match (forced rows r.terms l).1, r.high with
    | some lo, some h => decide (h < lo)
    | _, _ => false) ||
  (match (forced rows r.terms l).2, r.low with
    | some hi, some b => decide (hi < b)
    | _, _ => false)

/-- `Σ |yᵢ| wᵢ`, `wᵢ` being the width of the limits of row `i`; `none` if one has a side only. -/
def spread (rows : Array Row) : List (Nat × Rat) → Option Rat
  | [] => some 0
  | (i, y) :: rest =>
    match rows[i]? with
    | some r =>
      match r.low, r.high, spread rows rest with
      | some a, some b, some s => some ((if y < 0 then -y else y) * (b - a) + s)
      | _, _, _ => none
    | none => none

/-- Whether the direction `d` changes no measure and does change the expression of `r`. -/
def unseen (rows : Array Row) (supposed : Std.HashSet Nat) (r : Row) (d : Nat → Rat) : Bool :=
  decide (value d r.terms ≠ 0) &&
    (List.range rows.size).all fun i => supposed.contains i ||
      match rows[i]? with
      | some m => value d m.terms == 0
      | none => true

/-- Whether one test holds. -/
def Hypothesis.ok (rows : Array Row) (supposed : Std.HashSet Nat) (t : Hypothesis) : Bool :=
  (rows[t.row]?.any fun r => r.terms == t.tested.terms && r.low == t.tested.low &&
    r.high == t.tested.high) && supposed.contains t.row &&
  (match t.rejection with
    | some l => usesMeasures supposed l && refutes rows t.tested l &&
        meetsKept rows supposed (sparsePoint t.point)
    | none => meetsKept rows supposed (sparsePoint t.point) &&
        t.tested.admits (value (sparsePoint t.point) t.tested.terms)) &&
  (match t.detect with
    | some l => usesMeasures supposed l && (forced rows t.tested.terms l).1.isSome &&
        (spread rows l).isSome
    | none => true) &&
  (match t.blind with
    | some d => unseen rows supposed t.tested (sparsePoint d)
    | none => true)

/-- A verified `hypothesis-test` certificate. -/
structure VerifiedHypothesisTest where
  /-- The measures and hypotheses. -/
  rows : Array Row
  /-- Their names. -/
  names : Array String
  /-- The rows that are hypotheses. -/
  supposed : Std.HashSet Nat
  /-- The tests. -/
  tests : List Hypothesis
  /-- **Proof**: each test holds. -/
  valid : ∀ t ∈ tests, t.ok rows supposed = true

/-- Why a test does not hold. -/
def Hypothesis.reason (rows : Array Row) (names : Array String) (supposed : Std.HashSet Nat)
    (t : Hypothesis) : String :=
  let name := s!"\"{names.getD t.row "?"}\""
  let bad := (List.range rows.size).filter fun i => !supposed.contains i &&
    match rows[i]? with
    | some r => !r.admits (value (sparsePoint t.point) r.terms)
    | none => false
  if !bad.isEmpty then
    s!"{name}: the point does not meet the measures \
      {", ".intercalate ((bad.take 5).map fun i => s!"\"{names.getD i "?"}\"")}"
  else if t.rejection.any fun l => !usesMeasures supposed l then
    s!"{name}: a rejection may not rest on a hypothesis"
  else if t.rejection.any fun l => !refutes rows t.tested l then
    s!"{name}: the measures used do not force it beyond its tolerance"
  else if t.rejection.isNone &&
      !t.tested.admits (value (sparsePoint t.point) t.tested.terms) then
    s!"{name}: the point does not meet the hypothesis"
  else if t.detect.any fun l => !usesMeasures supposed l ||
      (forced rows t.tested.terms l).1.isNone || (spread rows l).isNone then
    s!"{name}: detect: the multipliers must be of measures with two limits and add up to the \
      expression of the hypothesis"
  else s!"{name}: blind: the direction changes a measure, or not the hypothesis"

/-- Validate a raw `hypothesis-test` certificate. -/
def verifyHypothesisTest (c : HypothesisTestLit) : Except String VerifiedHypothesisTest := do
  unless c.kind = "hypothesis-test" do
    throw s!"kind: expected \"hypothesis-test\", got \"{c.kind}\""
  let n := c.unknowns.size
  let names := c.rows.map (·.name)
  let mut index : Std.HashMap String Nat := {}
  for i in [0:names.size] do
    let name := names.getD i ""
    if index.contains name then throw s!"rows: two rows are named \"{name}\""
    index := index.insert name i
  let rows ← c.rows.mapM fun r => do
    let what := s!"row \"{r.name}\""
    let terms ← linearTerms what n r.terms
    let low ← linearSide what r.low
    let high ← linearSide what r.high
    if let (some l, some h) := (low, high) then
      if h < l then throw s!"{what}: low is above high"
    pure ({ terms, low, high } : Row)
  let find (what name : String) : Except String Nat :=
    match index[name]? with
    | some i => pure i
    | none => throw s!"{what}: there is no row named \"{name}\""
  let supposed ← c.hypotheses.foldlM (init := ({} : Std.HashSet Nat)) fun s a => do
    pure (s.insert (← find "hypotheses" a))
  let tests ← c.tests.toList.mapM fun t => do
    let what := s!"test of \"{t.hypothesis}\""
    let row ← find what t.hypothesis
    unless supposed.contains row do throw s!"{what}: it is not listed in hypotheses"
    let tested := rows.getD row { terms := [], low := none, high := none }
    let multipliers (a : Array (Nat × RatLit)) := linearTerms what rows.size a "row"
    let (rejection, point) ← match t.rejected, t.consistent with
      | some r, none => do
        pure (some (← multipliers r.using), ← conflictPoint what n r.point)
      | none, some p => do pure (none, ← conflictPoint what n p.point)
      | _, _ => throw s!"{what}: give either \"rejected\" or \"consistent\""
    let detect ← t.detect.mapM multipliers
    let blind ← t.blind.mapM (conflictPoint what n)
    if detect.isSome && blind.isSome then throw s!"{what}: both detect and blind"
    pure ({ row, tested, rejection, point, detect, blind } : Hypothesis)
  if tests.isEmpty then throw "tests: none given"
  if h : tests.all (·.ok rows supposed) = true then
    pure ⟨rows, names, supposed, tests, List.all_eq_true.mp h⟩
  else
    let reasons := (tests.filter fun t => !t.ok rows supposed).take 3
    throw ("; ".intercalate (reasons.map (·.reason rows names supposed)))

/-- `verifyHypothesisTest` of a certificate's JSON value. -/
def verifyHypothesisTestOfJson (j : Json) : Except String VerifiedHypothesisTest := do
  verifyHypothesisTest (← fromJson? (α := HypothesisTestLit) j)

/-- Parse a JSON string and `verifyHypothesisTest` it. -/
def verifyHypothesisTestJson (s : String) : Except String VerifiedHypothesisTest := do
  let j ← Json.parse s
  verifyHypothesisTestOfJson j

/-- What one test says. -/
def Hypothesis.describe (rows : Array Row) (names : Array String) (t : Hypothesis) : String :=
  let name := s!"\"{names.getD t.row "?"}\""
  let verdict := match t.rejection with
    | some l =>
      let (low, high) := forced rows t.tested.terms l
      let range := match low, high with
        | some a, some b => s!" (the measures force [{showShort a}, {showShort b}])"
        | some a, none => s!" (the measures force at least {showShort a})"
        | none, some b => s!" (the measures force at most {showShort b})"
        | none, none => ""
      s!"{name} is rejected{range}"
    | none => s!"{name} is consistent with the measures, which does not confirm it"
  let unseen := match t.detect.bind (spread rows), t.blind with
    | some d, _ => s!"; a departure above {showShort d} from its tolerance is certain to show"
    | none, some _ => "; no measure can show a departure from it"
    | none, none => ""
  verdict ++ unseen

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreOptimizationHypothesis

open Englib.Run Englib.Cert

/-- Checks `hypothesis-test` certificates. -/
def checkHypothesisTest : KindCheck := .json fun j => do
  let V ← verifyHypothesisTestOfJson j
  let shown := (V.tests.take 4).map (·.describe V.rows V.names)
  let more := if 4 < V.tests.length then s!"; and {V.tests.length - 4} more" else ""
  let verdict := if V.tests.any (·.rejection.isSome) then "hypothesis-rejected"
    else "hypotheses-consistent"
  pure (verdict,
    s!"  ({"; ".intercalate shown}{more}; ",
    ["every measure is within its stated limits: a wrong reading can look like a wrong \
       hypothesis",
      "the linear rows describe the object",
      "each hypothesis is tested alone: several may each be consistent and not all hold"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "hypothesis-test", check := checkHypothesisTest }]

end Englib.Cert.Kinds.CoreOptimizationHypothesis
