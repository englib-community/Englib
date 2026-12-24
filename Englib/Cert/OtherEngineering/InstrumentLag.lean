/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Exp.Defs

/-!
# Instrument lag certificates (JSON)

An `instrument-lag` certificate claims that a first-order instrument (a thermometer, a pressure
gauge with a damper) reads within a tolerance of a steady value after a waiting time, and at every
later time, whatever it read at the start within a given error
(`Englib.OtherEngineering.Instrument`): the error shrinks as `e^(−t/τ)`. The checker bounds the
exponential exactly.

```json
{ "kind": "instrument-lag", "timeConstant": {...}, "initialError": {...}, "time": {...},
  "tolerance": {...} }
```

Units: one time unit for `τ` and `t`; the measured unit for the errors.

## Main definitions

* `Cert.InstrumentLagLit`, `Cert.VerifiedInstrumentLag`, `Cert.verifyInstrumentLagJson`.

## Main statements

* `Cert.VerifiedInstrumentLag.within` (in `Englib.Cert.OtherEngineering.InstrumentLag.Meaning`):
  **every lagging reading is within the tolerance** after
  the wait and at every later time.

## Tags

certificate, JSON, instrument lag, time constant, first-order
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure InstrumentLagLit where
  /-- Must be `"instrument-lag"`. -/
  kind : String
  /-- Time constant of the instrument. -/
  timeConstant : RatLit
  /-- Largest error at the start. -/
  initialError : RatLit
  /-- Waiting time. -/
  time : RatLit
  /-- Largest error claimed after the wait. -/
  tolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive time constant, non-negative wait and error, and `e₀ e^(−t/τ) ≤ tol`
through an upper bound of the exponential. -/
def InstrumentLagCheck (tau e0 t tol : Rat) : Prop :=
  0 < tau ∧ 0 ≤ t ∧ 0 ≤ e0 ∧ e0 * ExpBounds.expHiQ (-(t / tau)) ≤ tol

instance (tau e0 t tol : Rat) : Decidable (InstrumentLagCheck tau e0 t tol) := by
  unfold InstrumentLagCheck; infer_instance

/-- A verified `instrument-lag` certificate. -/
structure VerifiedInstrumentLag where
  /-- Time constant of the instrument. -/
  tau : Rat
  /-- Largest error at the start. -/
  e0 : Rat
  /-- Waiting time. -/
  t : Rat
  /-- Largest error claimed after the wait. -/
  tol : Rat
  /-- **Proof** of the check. -/
  ok : InstrumentLagCheck tau e0 t tol

/-- Validate a raw `instrument-lag` certificate. -/
def verifyInstrumentLag (cert : InstrumentLagLit) : Except String VerifiedInstrumentLag := do
  unless cert.kind = "instrument-lag" do
    throw s!"kind: expected \"instrument-lag\", got \"{cert.kind}\""
  checkVector "data" #[cert.timeConstant, cert.initialError, cert.time, cert.tolerance] 4
  let tau := cert.timeConstant.toRat
  let e0 := cert.initialError.toRat
  let t := cert.time.toRat
  let tol := cert.tolerance.toRat
  if hok : InstrumentLagCheck tau e0 t tol then
    pure ⟨tau, e0, t, tol, hok⟩
  else
    unless decide (0 < tau) do throw "timeConstant: must be positive"
    unless decide (0 ≤ t ∧ 0 ≤ e0) do throw "time, initialError: must not be negative"
    throw s!"lag: the error may still be {showShort (e0 * ExpBounds.expLoQ (-(t / tau)))} after \
      {showShort t}, more than the {showShort tol} claimed. Wait longer"

/-- `verifyInstrumentLag` of a certificate's JSON value. -/
def verifyInstrumentLagOfJson (j : Json) : Except String VerifiedInstrumentLag := do
  let cert ← fromJson? (α := InstrumentLagLit) j
  verifyInstrumentLag cert

/-- Parse a JSON string and `verifyInstrumentLag` it. -/
def verifyInstrumentLagJson (s : String) : Except String VerifiedInstrumentLag := do
  let j ← Json.parse s
  verifyInstrumentLagOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringInstrumentLag

open Englib.Run Englib.Cert

/-- Checks `instrument-lag` certificates. -/
def checkInstrumentLag : KindCheck := .json fun j => do
  let V ← verifyInstrumentLagOfJson j
  pure ("settled",
    s!"  (error at most {showShort (V.e0 * ExpBounds.expHiQ (-(V.t / V.tau)))}; ",
    ["a first-order instrument and a steady value: a changing value leaves a lag error",
      "the time constant at the conditions of use (flow, immersion)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "instrument-lag", check := checkInstrumentLag }]

end Englib.Cert.Kinds.OtherEngineeringInstrumentLag
