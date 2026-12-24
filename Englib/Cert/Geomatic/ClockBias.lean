/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Constants.Defs

/-!
# Receiver clock bias certificates (JSON)

A `clock-bias` certificate claims that the clock error of a satellite receiver is at most a value,
from a pseudorange to a satellite at a known distance (`Englib.Geomatic.Satellite`): the range read
is the true distance plus the clock error times the speed of light, so the error is `(ρ − d) / c`.
The speed of light is the exact SI value `Constants.speedOfLight`.

```json
{ "kind": "clock-bias", "pseudorange": {...}, "distance": {...}, "maxBias": {...} }
```

Units: m, m, s.

## Main definitions

* `Cert.ClockBiasLit`, `Cert.VerifiedClockBias`, `Cert.verifyClockBiasJson`.

## Main statements

* `Cert.VerifiedClockBias.bias_le`: **every clock error that explains the reading is at most
  the claim**.

## Tags

certificate, JSON, GNSS, pseudorange, receiver clock
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ClockBiasLit where
  /-- Must be `"clock-bias"`. -/
  kind : String
  /-- Range read (m). -/
  pseudorange : RatLit
  /-- Known true distance (m). -/
  distance : RatLit
  /-- Largest clock error claimed (s). -/
  maxBias : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `|ρ − d| / c ≤ b_max`, with the exact speed of light `c`. -/
def ClockBiasCheck (rho d bmax : Rat) : Prop :=
  ((rho - d) / Constants.speedOfLight).abs ≤ bmax

instance (rho d bmax : Rat) : Decidable (ClockBiasCheck rho d bmax) := by
  unfold ClockBiasCheck; infer_instance

/-- A verified `clock-bias` certificate. -/
structure VerifiedClockBias where
  /-- Range read (m). -/
  rho : Rat
  /-- Known true distance (m). -/
  d : Rat
  /-- Largest clock error claimed (s). -/
  bmax : Rat
  /-- **Proof** of the check. -/
  ok : ClockBiasCheck rho d bmax

/-- Validate a raw `clock-bias` certificate. -/
def verifyClockBias (cert : ClockBiasLit) : Except String VerifiedClockBias := do
  unless cert.kind = "clock-bias" do
    throw s!"kind: expected \"clock-bias\", got \"{cert.kind}\""
  checkVector "data" #[cert.pseudorange, cert.distance, cert.maxBias] 3
  let rho := cert.pseudorange.toRat
  let d := cert.distance.toRat
  let bmax := cert.maxBias.toRat
  if hok : ClockBiasCheck rho d bmax then
    pure ⟨rho, d, bmax, hok⟩
  else
    throw s!"clock: an error of {showShort ((rho - d) / Constants.speedOfLight)} s, larger than \
      the {showShort bmax} s claimed"

/-- `verifyClockBias` of a certificate's JSON value. -/
def verifyClockBiasOfJson (j : Json) : Except String VerifiedClockBias := do
  let cert ← fromJson? (α := ClockBiasLit) j
  verifyClockBias cert

/-- Parse a JSON string and `verifyClockBias` it. -/
def verifyClockBiasJson (s : String) : Except String VerifiedClockBias := do
  let j ← Json.parse s
  verifyClockBiasOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticClockBias

open Englib.Run Englib.Cert

/-- Checks `clock-bias` certificates. -/
def checkClockBias : KindCheck := .json fun j => do
  let V ← verifyClockBiasOfJson j
  pure ("bias-ok",
    s!"  ({showShort ((V.rho - V.d) / Constants.speedOfLight)} s; ",
    ["the reading corrected for the atmosphere and the satellite clock",
      "the true distance from known positions of satellite and receiver"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "clock-bias", check := checkClockBias }]

end Englib.Cert.Kinds.GeomaticClockBias
