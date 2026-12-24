/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Resources.Nuclear.Validation.Defs

/-!
# Validated subcriticality certificates (JSON)

A `k-eff-validation` certificate gives a code, its benchmarks with their
parameters, and a calculation made with that code. **Outside the range of the
benchmarks it is refused**, whatever the margin:

```json
{ "kind": "k-eff-validation", "program": "...", "library": "...",
  "benchmarks": [{"measured": {}, "uncertainty": {}, "calculated": {},
                  "parameters": [{"name": "...", "value": {}}]}],
  "application": {"program": "...", "library": "...", "parameters": [],
                  "calculated": {}, "uncertainty": {}, "margin": {}} }
```

## Main definitions

* `Cert.ValidationLit`, `Cert.VerifiedValidation`, `Cert.verifyValidationJson`.

## Main statements

None here: in `Englib.Cert.Resources.Nuclear.Validation.Meaning`,
`Cert.VerifiedValidation.keffTrue_lt_one`: subcritical, given the evidence that the code errs no
more than on the benchmarks **in range**.

## Tags

certificate, validation, range of applicability, k_eff, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Nuclear

/-- A benchmark (raw). -/
structure BenchmarkLit where
  /-- Measured `k_eff`. -/
  measured : RatLit
  /-- Bound of the measurement error. -/
  uncertainty : RatLit
  /-- Calculated `k_eff`. -/
  calculated : RatLit
  /-- Parameters. -/
  parameters : Array ParameterLit
  deriving FromJson, ToJson, Repr

/-- An application (raw). -/
structure ApplicationLit where
  /-- Program and version used. -/
  program : String
  /-- Nuclear data used. -/
  library : String
  /-- Parameters. -/
  parameters : Array ParameterLit
  /-- Calculated `k_eff`. -/
  calculated : RatLit
  /-- Uncertainty, at least the worst bias. -/
  uncertainty : RatLit
  /-- Margin below `1`. -/
  margin : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) validation certificate. -/
structure ValidationLit where
  /-- Must be `"k-eff-validation"`. -/
  kind : String
  /-- Validated program and version. -/
  program : String
  /-- Nuclear data of the validation. -/
  library : String
  /-- Benchmarks. -/
  benchmarks : Array BenchmarkLit
  /-- The calculation to accept. -/
  application : ApplicationLit
  deriving FromJson, ToJson, Repr

/-- A verified validation certificate: the validated code and the application's tool,
parameters, calculated `k_eff`, uncertainty and margin. The real `k_eff` is left free: the model's
`Application` for any real `k_eff` is `VerifiedValidation.app` (in `Meaning`). -/
structure VerifiedValidation where
  /-- The validated code. -/
  code : ValidatedCode
  /-- The tool of the application. -/
  appCode : Code
  /-- The parameters of the application. -/
  parameters : Validity.Point
  /-- Calculated `k_eff`. -/
  keffCalc : Rat
  /-- All calculation uncertainties, added to `keffCalc`. -/
  uncertainty : Rat
  /-- Margin below `1`. -/
  margin : Rat
  /-- **Proof** of the check, range included: same tool, every parameter between two benchmarks,
  the uncertainty covers the worst bias, and `k_eff` with its uncertainty is below `1` with the
  (positive) margin. -/
  ok : (appCode = code.code ∧
      Validity.InHull (code.benchmarks.map Benchmark.parameters) parameters) ∧
    worstBiasQ code.benchmarks ≤ uncertainty ∧ 0 < margin ∧ keffCalc + uncertainty ≤ 1 - margin

section Parse

/-- Validate a raw validation certificate. -/
def verifyValidation (c : ValidationLit) : Except String VerifiedValidation := do
  unless c.kind = "k-eff-validation" do
    throw s!"kind: expected \"k-eff-validation\", got \"{c.kind}\""
  let bs ← (c.benchmarks.toList.zip (List.range c.benchmarks.size)).mapM fun (b, i) => do
    checkVector s!"benchmarks[{i}]" #[b.measured, b.uncertainty, b.calculated] 3
    if b.uncertainty.toRat < 0 then throw s!"benchmarks[{i}]: negative uncertainty"
    let p ← parseParameters s!"benchmarks[{i}]" b.parameters
    pure (⟨b.measured.toRat, b.uncertainty.toRat, b.calculated.toRat, p⟩ : Benchmark)
  let a := c.application
  checkVector "application" #[a.calculated, a.uncertainty, a.margin] 3
  let ps ← parseParameters "application" a.parameters
  let code : ValidatedCode := ⟨⟨c.program, c.library⟩, bs⟩
  let tests := bs.map Benchmark.parameters
  unless a.program = c.program ∧ a.library = c.library do
    throw "out of range: the application uses another program or library"
  if ps.isEmpty then throw "out of range: the application gives no parameter"
  for x in ps do
    unless decide (Validity.Between tests x.1 x.2) do
      throw (outOfRange tests x.1 x.2)
  if hr : Validity.InHull tests ps then
    if hc : (⟨a.program, a.library⟩ : Code) = ⟨c.program, c.library⟩ then
      if hu : worstBiasQ bs ≤ a.uncertainty.toRat then
        if hb : 0 < a.margin.toRat ∧
            a.calculated.toRat + a.uncertainty.toRat ≤ 1 - a.margin.toRat then
          pure ⟨code, ⟨a.program, a.library⟩, ps, a.calculated.toRat, a.uncertainty.toRat,
            a.margin.toRat, ⟨⟨hc, hr⟩, hu, hb⟩⟩
        else throw "k with uncertainty is not below 1 with the (positive) margin"
      else throw s!"uncertainty is less than the worst bias {worstBiasQ bs}"
    else throw "out of range: the application uses another program or library"
  else throw "out of range: the application omits a parameter of the benchmarks"

/-- `verifyValidation` of a certificate's JSON value. -/
def verifyValidationOfJson (j : Json) : Except String VerifiedValidation := do
  let c ← fromJson? (α := ValidationLit) j
  verifyValidation c

/-- Parse a JSON string and `verifyValidation` it. -/
def verifyValidationJson (s : String) : Except String VerifiedValidation := do
  let j ← Json.parse s
  verifyValidationOfJson j

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ResourcesNuclearValidation

open Englib.Run Englib.Cert

/-- Checks `k-eff-validation` certificates. -/
def checkKEffValidation : KindCheck := .custom fun kind contents report => do
  match verifyValidationJson contents with
  | .ok V =>
    let n := V.code.benchmarks.length
    let evidence := ["in range, the code errs no more than on the benchmarks",
      "the margin is sufficient"]
    report true [("kind", kind), ("verdict", "validated-subcritical"), ("benchmarks", n),
      ("evidenceNeeded", toJson evidence)]
      (s!"  (subcritical, in the range of {n} benchmarks; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "k-eff-validation", check := checkKEffValidation }]

end Englib.Cert.Kinds.ResourcesNuclearValidation
