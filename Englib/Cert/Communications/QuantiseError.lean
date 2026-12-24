/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic

/-!
# Quantisation error certificates (JSON)

A `quantise-error` certificate claims that rounding samples to a step keeps every sample within a
tolerance (`Englib.Communications.Signal.Digital`): rounding to the nearest multiple of `s` errs by
at most `s / 2`.

```json
{ "kind": "quantise-error", "step": {...}, "tolerance": {...} }
```

Units: the signal's unit.

## Main definitions

* `Cert.QuantiseErrorLit`, `Cert.VerifiedQuantiseError`, `Cert.verifyQuantiseErrorJson`.

## Main statements

* `Cert.VerifiedQuantiseError.within` (in `Englib.Cert.Communications.QuantiseError.Meaning`):
  **every sample is within the tolerance claimed**.

## Tags

certificate, JSON, quantisation, rounding, signal
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure QuantiseErrorLit where
  /-- Must be `"quantise-error"`. -/
  kind : String
  /-- Quantisation step. -/
  step : RatLit
  /-- Largest error claimed. -/
  tolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive step and `s / 2` at most the tolerance. -/
def QuantiseErrorCheck (s tol : Rat) : Prop :=
  0 < s ∧ s / 2 ≤ tol

instance (s tol : Rat) : Decidable (QuantiseErrorCheck s tol) := by
  unfold QuantiseErrorCheck; infer_instance

/-- A verified `quantise-error` certificate. -/
structure VerifiedQuantiseError where
  /-- Quantisation step. -/
  s : Rat
  /-- Largest error claimed. -/
  tol : Rat
  /-- **Proof** of the check. -/
  ok : QuantiseErrorCheck s tol

/-- Validate a raw `quantise-error` certificate. -/
def verifyQuantiseError (cert : QuantiseErrorLit) : Except String VerifiedQuantiseError := do
  unless cert.kind = "quantise-error" do
    throw s!"kind: expected \"quantise-error\", got \"{cert.kind}\""
  checkVector "data" #[cert.step, cert.tolerance] 2
  let s := cert.step.toRat
  let tol := cert.tolerance.toRat
  if hok : QuantiseErrorCheck s tol then
    pure ⟨s, tol, hok⟩
  else
    unless decide (0 < s) do throw "step: must be positive"
    throw s!"error: up to {showShort (s / 2)}, more than the {showShort tol} claimed. A step of \
      {showShort (2 * tol)} meets it"

/-- `verifyQuantiseError` of a certificate's JSON value. -/
def verifyQuantiseErrorOfJson (j : Json) : Except String VerifiedQuantiseError := do
  let cert ← fromJson? (α := QuantiseErrorLit) j
  verifyQuantiseError cert

/-- Parse a JSON string and `verifyQuantiseError` it. -/
def verifyQuantiseErrorJson (s : String) : Except String VerifiedQuantiseError := do
  let j ← Json.parse s
  verifyQuantiseErrorOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CommunicationsQuantiseError

open Englib.Run Englib.Cert

/-- Checks `quantise-error` certificates. -/
def checkQuantiseError : KindCheck := .json fun j => do
  let V ← verifyQuantiseErrorOfJson j
  pure ("within",
    s!"  (error ≤ {showShort (V.s / 2)}; ",
    ["rounding to the nearest step over an unlimited range: clipping at full scale is another \
        check",
      "noise added before rounding is not counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "quantise-error", check := checkQuantiseError }]

end Englib.Cert.Kinds.CommunicationsQuantiseError
