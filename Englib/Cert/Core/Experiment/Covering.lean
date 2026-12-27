/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Experiment.Covering.Defs

/-!
# Certificates: covering arrays (JSON)

A `covering-array` certificate holds factors with their levels, a list of tests, and combinations
that are forbidden. The claim: every combination of levels of any `strength` factors is in at least
one test, unless it is impossible (`Englib.Core.Experiment.Covering`).

```json
{ "kind": "covering-array", "strength": 2,
  "factors": [ {"name": "os", "levels": ["Linux", "macOS", "Windows"]},
               {"name": "browser", "levels": ["Firefox", "Safari"]},
               {"name": "screen", "levels": ["small", "large"]} ],
  "forbidden": [ {"os": "Linux", "browser": "Safari"}, {"os": "Windows", "browser": "Safari"} ],
  "tests": [ ["Linux", "Firefox", "small"], ["Linux", "Firefox", "large"],
             ["macOS", "Safari", "small"], ["macOS", "Safari", "large"],
             ["macOS", "Firefox", "small"], ["Windows", "Firefox", "small"],
             ["Windows", "Firefox", "large"] ],
  "atLeast": {"factors": ["os", "screen"], "tests": 6} }
```

* `forbidden`: combinations (of any number of factors) that no test may have.
* `impossible`: combinations that no permitted test has although they do not hold a forbidden one,
  each with the factor that shows it (`because`): with each of its levels, the combination holds one
  that is forbidden or is in this list before it.
* `notCovered`: combinations that the plan does not cover and says so.
* `atLeast`: a number of tests that no plan with the same claim can go below: the different
  combinations of the `factors` named, as many as the strength, in these tests.

## Main definitions

* `Cert.CoveringLit`, `Cert.VerifiedCovering`, `Cert.verifyCoveringJson`.

## Main statements

In `Englib.Cert.Core.Experiment.Covering.Meaning`: `Cert.VerifiedCovering.covered`, `isComplete`,
`le_length`.

## Tags

certificate, JSON, covering array, combinatorial testing, pairwise, constraint, configuration
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.Covering

/-- The most steps of one certificate: sets of factors times tests, plus combinations. A limit of
this library, for time only: some tens of seconds. -/
def coveringWorkMax : Nat := 1000000000

/-- A factor with its levels. -/
structure CoveringFactorLit where
  /-- Its name. -/
  name : String
  /-- The names of its levels. -/
  levels : Array String
  deriving FromJson, ToJson

/-- A combination that is shown impossible. -/
structure CoveringImpossibleLit where
  /-- The combination: a level for each of some factors, by name. -/
  combination : Json
  /-- The factor that shows it. -/
  because : String
  deriving FromJson, ToJson

/-- A lower bound on the number of tests. -/
structure CoveringBoundLit where
  /-- As many factors as the strength. -/
  factors : Array String
  /-- No plan has fewer tests. -/
  tests : Nat
  deriving FromJson, ToJson

/-- Raw (untrusted) `covering-array` certificate. -/
structure CoveringLit where
  /-- Must be `"covering-array"`. -/
  kind : String
  /-- The factors. -/
  factors : Array CoveringFactorLit
  /-- Every combination of this many factors is wanted. -/
  strength : Nat
  /-- The level of each factor in each test, by name. -/
  tests : Array (Array String)
  /-- The combinations that no test may have. -/
  forbidden : Option (Array Json) := none
  /-- The combinations that no permitted test has, in an order in which each follows. -/
  impossible : Option (Array CoveringImpossibleLit) := none
  /-- The combinations given up. -/
  notCovered : Option (Array Json) := none
  /-- A lower bound on the number of tests. -/
  atLeast : Option CoveringBoundLit := none
  deriving FromJson, ToJson

/-- A verified `covering-array` certificate. -/
structure VerifiedCovering where
  /-- The factors and their levels, by name. -/
  factors : Array CoveringFactorLit
  /-- The plan and what is said of it. -/
  P : Problem
  /-- What no test has, by sort. -/
  tally : Tally
  /-- **Proof**: that is what the scan finds. -/
  tally_eq : P.tally = tally
  /-- **Proof**: nothing is missing. -/
  complete : tally.missing = 0
  /-- **Proof** of the rest of the check. -/
  ok : P.checkRest = true

namespace Plans

/-- The number of a factor. -/
def factorIndex (what : String) (fs : Array CoveringFactorLit) (n : String) : Except String Nat :=
  match fs.findIdx? (·.name == n) with
  | some j => pure j
  | none => throw s!"{what}: unknown factor \"{n}\""

/-- The number of a level of the factor `j`. -/
def levelIndex (what : String) (fs : Array CoveringFactorLit) (j : Nat) (l : String) :
    Except String Nat :=
  match fs[j]? with
  | none => throw s!"{what}: too many levels"
  | some f => match f.levels.findIdx? (· == l) with
    | some a => pure a
    | none => throw s!"{what}: \"{l}\" is not a level of {f.name}"

/-- A combination, from an object with the level of each of some factors. -/
def readCombo (what : String) (fs : Array CoveringFactorLit) (j : Json) : Except String Combo := do
  let kv ← j.getObj?.mapError fun _ => s!"{what}: an object, a level for each of some factors"
  if kv.toList.isEmpty then throw s!"{what}: empty"
  kv.toList.mapM fun (n, l) => do
    let i ← factorIndex what fs n
    let l ← l.getStr?.mapError fun _ => s!"{what}.{n}: the name of a level"
    pure (i, ← levelIndex what fs i l)

/-- A combination in words. -/
def comboText (fs : Array CoveringFactorLit) (c : Combo) : String :=
  let sorted := c.mergeSort fun p q => p.1 ≤ q.1
  ", ".intercalate <| sorted.map fun (j, a) => match fs[j]? with
    | some f => s!"{f.name} = {f.levels.getD a "?"}"
    | none => "?"

/-- The first claim of an impossible combination that does not follow: its number and the level that
leaves it possible. -/
def notImpossible (levels : Array Nat) :
    List Combo → List (Combo × Nat) → Nat → Option (Nat × Nat × Nat)
  | _, [], _ => none
  | known, (c, f) :: r, i =>
    match (List.range (levels.getD f 0)).find? fun a => !known.any (·.within ((f, a) :: c)) with
    | some a => some (i, f, a)
    | none => notImpossible levels (c :: known) r (i + 1)

end Plans

open Plans

/-- Validate a raw `covering-array` certificate. -/
def verifyCovering (c : CoveringLit) : Except String VerifiedCovering := do
  unless c.kind = "covering-array" do
    throw s!"kind: expected \"covering-array\", got \"{c.kind}\""
  let fs := c.factors
  for f in fs, j in [0:fs.size] do
    if (fs.findIdx? (·.name == f.name)) ≠ some j then
      throw s!"factors[{j}]: \"{f.name}\" is there twice"
    if f.levels.isEmpty then throw s!"factors[{j}].levels: at least one"
    for l in f.levels, a in [0:f.levels.size] do
      if f.levels.findIdx? (· == l) ≠ some a then
        throw s!"factors[{j}].levels: \"{l}\" is there twice"
  let levels := fs.map (·.levels.size)
  unless 1 ≤ c.strength && c.strength ≤ fs.size do
    throw s!"strength: from 1 to the number of factors, {fs.size}"
  let tests ← c.tests.mapIdxM fun i t => do
    let w := s!"tests[{i}]"
    unless t.size = fs.size do throw s!"{w}: expected {fs.size} levels, got {t.size}"
    t.mapIdxM fun j l => levelIndex w fs j l
  let forbidden ← (c.forbidden.getD #[]).mapIdxM fun i j => readCombo s!"forbidden[{i}]" fs j
  let forbidden := forbidden.toList
  for x in tests, i in [0:tests.size] do
    if let some d := forbidden.find? (·.inTest x) then
      throw s!"tests[{i}]: it has the forbidden combination {comboText fs d}"
  let impossible ← (c.impossible.getD #[]).mapIdxM fun i r => do
    let w := s!"impossible[{i}]"
    pure (← readCombo w fs r.combination, ← factorIndex w fs r.because)
  let impossible := impossible.toList
  if let some (i, f, a) := notImpossible levels forbidden impossible 0 then
    let d := (impossible.getD i default).1
    throw s!"impossible[{i}]: not shown: {comboText fs d} together with {comboText fs [(f, a)]} \
      holds no combination known to be impossible"
  let notCovered ← (c.notCovered.getD #[]).mapIdxM fun i j => readCombo s!"notCovered[{i}]" fs j
  let sets := (comboCounts c.strength (levels.toList.map fun _ => 1)).getD c.strength 0
  let combos := (comboCounts c.strength levels.toList).getD c.strength 0
  let work := sets * tests.size + combos
  if coveringWorkMax < work then
    throw s!"{sets} sets of {c.strength} factors, {tests.size} tests and {combos} combinations: \
      above the limit of {coveringWorkMax} steps; take a lower strength, or fewer factors at a time"
  let mut P : Problem := {
    levels, tests := tests.toList, strength := c.strength, forbidden, impossible
    notCovered := notCovered.toList, atLeast := none }
  if let some b := c.atLeast then
    let S := (← b.factors.mapM (factorIndex "atLeast" fs)).toList
    unless S.length = c.strength && S.Nodup do
      throw s!"atLeast.factors: {c.strength} different factors"
    unless P.boundOk S b.tests do
      throw s!"atLeast: the tests have only {(distinct (P.tests.map (project S))).length} \
        different combinations of these factors, not {b.tests}"
    P := { P with atLeast := some (S, b.tests) }
  match ht : P.tally with
  | tally =>
    if hm : tally.missing = 0 then
      if h : P.checkRest = true then return ⟨fs, P, tally, ht, hm, h⟩
      else throw "internal: the check failed"
    else
      let more := if tally.missing ≤ tally.first.length then "" else "; …"
      throw s!"{tally.missing} of {combos} combinations of {c.strength} levels are in no test, not \
        shown impossible and not listed: {"; ".intercalate (tally.first.map (comboText fs))}{more}"

/-- `verifyCovering` of a certificate's JSON value. -/
def verifyCoveringOfJson (j : Json) : Except String VerifiedCovering := do
  verifyCovering (← fromJson? (α := CoveringLit) j)

/-- Parse a JSON string and `verifyCovering` it. -/
def verifyCoveringJson (s : String) : Except String VerifiedCovering := do
  verifyCoveringOfJson (← Json.parse s)

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreExperimentCovering

open Englib.Run Englib.Cert Englib.Cert.Plans Englib.Covering

/-- Checks `covering-array` certificates. -/
def checkCovering : KindCheck := .json fun j => do
  let V ← verifyCoveringOfJson j
  let P := V.P
  let n := P.tests.length
  let combos := (comboCounts P.strength P.levels.toList).getD P.strength 0
  let all := combos - V.tally.impossible - V.tally.listed
  let bound := match P.atLeast with
    | none => ""
    | some (_, b) => if b = n then "; no plan has fewer tests"
        else s!"; no plan has fewer than {b} tests"
  let gone := if V.tally.impossible = 0 then "" else
    s!", {V.tally.impossible} more are impossible"
  let given := if V.tally.listed = 0 then "" else
    s!", {V.tally.listed} are NOT COVERED: those that hold " ++
      "; or ".intercalate ((P.notCovered.take missingShown).map (comboText V.factors)) ++
      if missingShown < P.notCovered.length then "; …" else ""
  pure ("proved", s!"  ({n} tests have {all} of the {combos} combinations of levels of any \
      {P.strength} of {P.levels.size} factors{gone}{given}{bound}; ",
    [s!"a failure that needs {P.strength + 1} or more particular levels together may be missed",
      "the factors, their levels and the forbidden combinations are those of the real product",
      "each test shows a failure when there is one"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "covering-array", check := checkCovering,
    help := "  kind = covering-array: every combination of levels of any few factors is in some\n" ++
      "    test, or is impossible because of the forbidden combinations\n" }]

end Englib.Cert.Kinds.CoreExperimentCovering
