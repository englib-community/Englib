/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Automotive.CrashPulse.Defs

/-!
# Crash pulse certificates (JSON)

A `crash-pulse` certificate claims that stopping from a speed over a crush distance decelerates on
average by at most a value, and so with any longer crush (`Englib.Automotive.CrashPulse`): `v² / (2
s)`.

```json
{ "kind": "crash-pulse", "speed": {...}, "crush": {...}, "maxDeceleration": {...} }
```

Units: m/s, m, m/s².

## Main definitions

* `Cert.CrashPulseLit`, `Cert.VerifiedCrashPulse`, `Cert.verifyCrashPulseJson`.

## Main statements

* `Cert.VerifiedCrashPulse.gentle` (in `Englib.Cert.Automotive.CrashPulse.Meaning`): **the pulse is
  at most as hard as claimed**.

## Tags

certificate, JSON, crash pulse, crush, crashworthiness
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CrashPulseLit where
  /-- Must be `"crash-pulse"`. -/
  kind : String
  /-- Impact speed (m/s). -/
  speed : RatLit
  /-- Crush distance (m). -/
  crush : RatLit
  /-- Largest mean deceleration claimed (m/s²). -/
  maxDeceleration : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive crush and the mean deceleration at most the claim. -/
def CrashPulseCheck (v s amax : Rat) : Prop :=
  0 < s ∧ CrashPulse.decelerationQ v s ≤ amax

instance (v s amax : Rat) : Decidable (CrashPulseCheck v s amax) := by
  unfold CrashPulseCheck; infer_instance

/-- A verified `crash-pulse` certificate. -/
structure VerifiedCrashPulse where
  /-- Impact speed (m/s). -/
  v : Rat
  /-- Crush distance (m). -/
  s : Rat
  /-- Largest mean deceleration claimed (m/s²). -/
  amax : Rat
  /-- **Proof** of the check. -/
  ok : CrashPulseCheck v s amax

/-- Validate a raw `crash-pulse` certificate. -/
def verifyCrashPulse (cert : CrashPulseLit) : Except String VerifiedCrashPulse := do
  unless cert.kind = "crash-pulse" do
    throw s!"kind: expected \"crash-pulse\", got \"{cert.kind}\""
  checkVector "data" #[cert.speed, cert.crush, cert.maxDeceleration] 3
  let v := cert.speed.toRat
  let s := cert.crush.toRat
  let amax := cert.maxDeceleration.toRat
  if hok : CrashPulseCheck v s amax then
    pure ⟨v, s, amax, hok⟩
  else
    unless decide (0 < s) do throw "crush: must be positive"
    throw s!"deceleration: {showShort (CrashPulse.decelerationQ v s)} m/s² on average, more than \
      the \
      {showShort amax} claimed. {showShort (v ^ 2 / (2 * amax))} m of crush is enough"

/-- `verifyCrashPulse` of a certificate's JSON value. -/
def verifyCrashPulseOfJson (j : Json) : Except String VerifiedCrashPulse := do
  let cert ← fromJson? (α := CrashPulseLit) j
  verifyCrashPulse cert

/-- Parse a JSON string and `verifyCrashPulse` it. -/
def verifyCrashPulseJson (s : String) : Except String VerifiedCrashPulse := do
  let j ← Json.parse s
  verifyCrashPulseOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AutomotiveCrashPulse

open Englib.Run Englib.Cert

/-- Checks `crash-pulse` certificates. -/
def checkCrashPulse : KindCheck := .json fun j => do
  let V ← verifyCrashPulseOfJson j
  pure ("gentle",
    s!"  ({showShort (CrashPulse.decelerationQ V.v V.s)} m/s²; ",
    ["a mean over the crush: peaks are higher",
      "the occupant's deceleration depends on the restraints"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "crash-pulse", check := checkCrashPulse }]

end Englib.Cert.Kinds.AutomotiveCrashPulse
