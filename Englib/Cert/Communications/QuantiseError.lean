/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Communications.Signal.Digital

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

* `Cert.VerifiedQuantiseError.within`: **every sample is within the tolerance claimed**.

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
def QuantiseErrorCheck (s tol : ℚ) : Prop :=
  0 < s ∧ s / 2 ≤ tol

instance (s tol : ℚ) : Decidable (QuantiseErrorCheck s tol) := by
  unfold QuantiseErrorCheck; infer_instance

/-- A verified `quantise-error` certificate. -/
structure VerifiedQuantiseError where
  /-- Quantisation step. -/
  s : ℚ
  /-- Largest error claimed. -/
  tol : ℚ
  /-- **Proof** of the check. -/
  ok : QuantiseErrorCheck s tol

/-- **Every sample is within the tolerance claimed.** -/
theorem VerifiedQuantiseError.within (V : VerifiedQuantiseError) (x : ℚ) :
    |x - Digital.quantise V.s x| ≤ V.tol :=
  (Digital.abs_sub_quantise_le V.ok.1 x).trans V.ok.2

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

/-- Parse a JSON string and `verifyQuantiseError` it. -/
def verifyQuantiseErrorJson (s : String) : Except String VerifiedQuantiseError := do
  let j ← Json.parse s
  let cert ← fromJson? (α := QuantiseErrorLit) j
  verifyQuantiseError cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CommunicationsQuantiseError

open Englib.Run Englib.Cert

/-- Checks `quantise-error` certificates. -/
def checkQuantiseError : KindCheck := .simple fun contents => do
  let V ← verifyQuantiseErrorJson contents
  pure ("within",
    s!"  (error ≤ {showShort (V.s / 2)}; ",
    ["rounding to the nearest step over an unlimited range: clipping at full scale is another \
        check",
      "noise added before rounding is not counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "quantise-error", check := checkQuantiseError }]

end Englib.Cert.Kinds.CommunicationsQuantiseError
