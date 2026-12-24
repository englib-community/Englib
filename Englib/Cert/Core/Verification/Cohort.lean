/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Verification.Cohort.Defs

/-!
# Mesh studies over a cohort: certificates (JSON)

A `cohort-convergence` certificate gives, for every case of a cohort (patients, geometries), the
result of the same quantity on several meshes, coarse to fine, the last one the reference
(`Englib.Core.Verification.Cohort`, after Galappaththige et al., PLOS Comput. Biol. 2022,
Section 3.1). A result is a list of samples: one for a scalar, several for a signal such as an
ECG. The claim: on the chosen `mesh`, the error of **every** case against its reference is at
most `maxError` (absolute, `‖v − r‖∞`, or relative, `‖v − r‖∞ / ‖r‖∞`), and, with `maxCov`, the
coefficient of variation of these errors over the cohort is at most `maxCov`.

```json
{ "kind": "cohort-convergence", "meshes": ["coarse", "medium", "fine"], "mesh": "medium",
  "error": "absolute", "maxError": {...}, "maxCov": {...},
  "cases": [ {"name": "patient 1", "results": [[{...}], [{...}], [{...}]]}, ... ],
  "quantity": "activation time at the base", "units": "ms" }
```

The report gives, mesh by mesh, the largest error and its case, and the coarsest mesh that the
first case alone would accept, next to the one the whole cohort accepts.

## Main definitions

* `Cert.CohortLit`, `Cert.VerifiedCohort`, `Cert.verifyCohortJson`.

## Main statements

In `Meaning`: `Cert.VerifiedCohort.error_le` (**every case's error on the chosen mesh is at
most `maxError`**) and `Cert.VerifiedCohort.cov_le`.

## Tags

certificate, JSON, solution verification, mesh convergence, cohort, patient-specific model
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.Verification.Cohort

/-- One case of a cohort: its results on every mesh, coarse to fine. -/
structure CohortCaseLit where
  /-- The case (for the report). -/
  name : String
  /-- The results, one list of samples per mesh, in the order of `meshes`. -/
  results : Array (Array RatLit)
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `cohort-convergence` certificate. -/
structure CohortLit where
  /-- Must be `"cohort-convergence"`. -/
  kind : String
  /-- The meshes, coarse to fine; the last is the reference. At least two. -/
  meshes : Array String
  /-- The mesh whose error is claimed (not the reference). -/
  mesh : String
  /-- `"absolute"` (`‖v − r‖∞`) or `"relative"` (`‖v − r‖∞ / ‖r‖∞`). -/
  error : String
  /-- Largest acceptable error of every case on `mesh`. -/
  maxError : RatLit
  /-- Largest acceptable coefficient of variation of the errors over the cohort, if any. -/
  maxCov : Option RatLit := none
  /-- The cases, at least one (two with `maxCov`). -/
  cases : Array CohortCaseLit
  /-- What is compared (for the report). -/
  quantity : Option String := none
  /-- Units of the quantity (for the report; relative errors have none). -/
  units : Option String := none
  deriving FromJson, ToJson, Repr

/-- `CovLe es c` when a bound `c` is given, `True` otherwise. -/
def CovOpt (es : List Rat) : Option Rat → Prop
  | none => True
  | some c => CovLe es c

instance (es : List Rat) : (c? : Option Rat) → Decidable (CovOpt es c?)
  | none => isTrue trivial
  | some c => inferInstanceAs (Decidable (CovLe es c))

/-- The check: at least one case, every case's error at most `m`, and the coefficient of
variation of the errors at most `c` when given. Each pair is (result on the mesh, reference). -/
def CohortCheck (rel : Bool) (data : List (List Rat × List Rat)) (m : Rat) (c? : Option Rat) :
    Prop :=
  data ≠ [] ∧ (∀ p ∈ data, ErrLe rel p.1 p.2 m) ∧
    CovOpt (data.map fun p => caseError rel p.1 p.2) c?

instance (rel : Bool) (data : List (List Rat × List Rat)) (m : Rat) (c? : Option Rat) :
    Decidable (CohortCheck rel data m c?) := by
  unfold CohortCheck; infer_instance

/-- A verified `cohort-convergence` certificate. -/
structure VerifiedCohort where
  /-- Relative errors? -/
  rel : Bool
  /-- For every case: its result on the chosen mesh and its reference. -/
  data : List (List Rat × List Rat)
  /-- Largest acceptable error. -/
  m : Rat
  /-- Largest acceptable coefficient of variation, if given. -/
  c? : Option Rat
  /-- **Proof** of the check. -/
  ok : CohortCheck rel data m c?

/-- A rational as a float, for messages only. -/
def cohortFloat (q : Rat) : Float := Float.ofInt (q * 2 ^ 64).floor / Float.ofNat (2 ^ 64)

/-- The coefficient of variation in floating point (for messages only). -/
def approxCov (es : List Rat) : Float :=
  Float.sqrt (cohortFloat (sumSqDev es / (es.length - 1 : Rat))) / cohortFloat (mean es)

/-- The case with the largest error, and that error (for messages only). -/
def worstCase (names : List String) (es : List Rat) : String × Rat :=
  (names.zip es).foldl (init := ("", 0)) fun acc p => if acc.2 < p.2 then p else acc

/-- Validate a raw `cohort-convergence` certificate. -/
def verifyCohort (cert : CohortLit) : Except String VerifiedCohort := do
  unless cert.kind = "cohort-convergence" do
    throw s!"kind: expected \"cohort-convergence\", got \"{cert.kind}\""
  let rel ← match cert.error with
    | "absolute" => pure false
    | "relative" => pure true
    | e => throw s!"error: \"{e}\" is unknown; expected \"absolute\" or \"relative\""
  let nm := cert.meshes.size
  if nm < 2 then throw "meshes: at least two (the last is the reference)"
  let some k := cert.meshes.toList.idxOf? cert.mesh |
    throw s!"mesh: \"{cert.mesh}\" is not one of meshes"
  if k + 1 = nm then throw s!"mesh: \"{cert.mesh}\" is the reference (the last mesh)"
  if cert.cases.isEmpty then throw "cases: at least one case"
  checkVector "maxError" #[cert.maxError] 1
  let m := cert.maxError.toRat
  unless decide (0 ≤ m) do throw s!"maxError: {showShort m} is negative"
  let c? := cert.maxCov.map (·.toRat)
  if let some c := cert.maxCov then
    checkVector "maxCov" #[c] 1
    if cert.cases.size < 2 then throw "maxCov: a coefficient of variation needs two cases"
  let mut all : List (List (List Rat)) := []
  for cs in cert.cases, i in [0:cert.cases.size] do
    unless cs.results.size = nm do
      throw s!"cases[{i}] ({cs.name}): {cs.results.size} results for {nm} meshes"
    for r in cs.results, j in [0:nm] do
      if r.isEmpty then throw s!"cases[{i}] ({cs.name}).results[{j}]: no sample"
      if r.any (·.den == 0) then throw s!"cases[{i}] ({cs.name}).results[{j}]: zero denominator"
    let rs := cs.results.toList.map fun r => r.toList.map (·.toRat)
    let ref := rs.getLastD []
    for r in rs, j in [0:nm] do
      unless r.length = ref.length do
        throw s!"cases[{i}] ({cs.name}).results[{j}]: {r.length} samples, the reference has \
          {ref.length}"
    if rel && !decide (0 < maxAbs ref) then
      throw s!"cases[{i}] ({cs.name}): the reference is zero, a relative error is undefined"
    all := all ++ [rs]
  let data := all.map fun rs => (rs.getD k [], rs.getLastD [])
  if hok : CohortCheck rel data m c? then
    pure ⟨rel, data, m, c?, hok⟩
  else
    let u := if rel then "" else cert.units.map (" " ++ ·) |>.getD ""
    let names := cert.cases.toList.map (·.name)
    let es := data.map fun p => caseError rel p.1 p.2
    let (w, e) := worstCase names es
    unless decide (∀ p ∈ data, ErrLe rel p.1 p.2 m) do
      let firstOk := decide (ErrLe rel (data.headD ([], [])).1 (data.headD ([], [])).2 m)
      let lesson := if firstOk then s!"; the first case alone ({names.headD ""}) meets it: a \
        single-case mesh study would have accepted this mesh (Galappaththige et al. 2022)"
        else ""
      throw s!"maxError: on mesh \"{cert.mesh}\" the error of {w} is {showShort e}{u}, above \
        {showShort m}{u}{lesson}"
    throw s!"maxCov: the coefficient of variation of the errors on mesh \"{cert.mesh}\" is \
      about {approxCov es}, above {showShort (c?.getD 0)} (or the mean error is zero)"

/-- `verifyCohort` of a certificate's JSON value. -/
def verifyCohortOfJson (j : Json) : Except String VerifiedCohort := do
  let cert ← fromJson? (α := CohortLit) j
  verifyCohort cert

/-- Parse a JSON string and `verifyCohort` it. -/
def verifyCohortJson (s : String) : Except String VerifiedCohort := do
  let j ← Json.parse s
  verifyCohortOfJson j

/-- The report: for each mesh but the reference, its largest error and case; the coarsest mesh
the first case alone accepts and the coarsest the cohort accepts (for messages only). -/
def cohortReport (cert : CohortLit) (rel : Bool) (m : Rat) : String := Id.run do
  let rs := cert.cases.toList.map fun cs => cs.results.toList.map fun r => r.toList.map (·.toRat)
  let names := cert.cases.toList.map (·.name)
  let nm := cert.meshes.size
  let mut parts : List String := []
  let mut firstMesh : Option String := none
  let mut cohortMesh : Option String := none
  for j in [0:nm - 1] do
    let es := rs.map fun r => caseError rel (r.getD j []) (r.getLastD [])
    let (w, e) := worstCase names es
    let cov := if es.length ≥ 2 then s!", CoV ≈ {approxCov es}" else ""
    parts := parts ++ [s!"{cert.meshes[j]!}: max {showShort e} ({w}){cov}"]
    if firstMesh.isNone && decide ((es.headD 0) ≤ m) then firstMesh := some cert.meshes[j]!
    if cohortMesh.isNone && es.all (fun x => decide (x ≤ m)) then
      cohortMesh := some cert.meshes[j]!
  let f := firstMesh.getD "none"
  let c := cohortMesh.getD "none"
  return s!"{"; ".intercalate parts}; coarsest mesh within {showShort m}: {f} for the first \
    case alone, {c} for the cohort"

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreVerificationCohort

open Englib.Run Englib.Cert

/-- Checks `cohort-convergence` certificates. -/
def checkCohort : KindCheck := .simple fun contents => do
  let j ← Json.parse contents
  let cert ← fromJson? (α := CohortLit) j
  let V ← verifyCohort cert
  pure ("within",
    s!"  ({V.data.length} cases, every error on \"{cert.mesh}\" ≤ {showShort V.m}; \
      {cohortReport cert V.rel V.m}; ",
    ["the results are those of the code on every case and mesh (the checker trusts them)",
      "the errors are against the finest mesh, not the exact solution: the reference must \
        itself be converged",
      "only the cases given: a new case may need its own study (Galappaththige et al. 2022)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cohort-convergence", check := checkCohort }]

end Englib.Cert.Kinds.CoreVerificationCohort
