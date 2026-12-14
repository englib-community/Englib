/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Geomatic.Satellite

/-!
# Receiver clock bias certificates (JSON)

A `clock-bias` certificate claims that the clock error of a satellite receiver is at most a value,
from a pseudorange to a satellite at a known distance (`Englib.Geomatic.Satellite`): the range read
is the true distance plus the clock error times the speed of light, so the error is `(ρ − d) / c`.
The speed of light is an input, with its source.

```json
{ "kind": "clock-bias", "pseudorange": {...}, "distance": {...}, "lightSpeed": {...}, "maxBias":
  {...} }
```

Units: m, m, m/s, s.

## Main definitions

* `Cert.ClockBiasLit`, `Cert.VerifiedClockBias`, `Cert.verifyClockBiasJson`.

## Main statements

* `Cert.VerifiedClockBias.bias_le`: **every clock error that explains the reading is at most
  the claim**.

## Tags

certificate, JSON, GNSS, pseudorange, receiver clock
-/

@[expose] public section

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ClockBiasLit where
  /-- Must be `"clock-bias"`. -/
  kind : String
  /-- Range read (m). -/
  pseudorange : RatLit
  /-- Known true distance (m). -/
  distance : RatLit
  /-- Speed of the signal (m/s). -/
  lightSpeed : RatLit
  /-- Largest clock error claimed (s). -/
  maxBias : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive speed and `|ρ − d| / c ≤ b_max`. -/
def ClockBiasCheck (rho d cl bmax : ℚ) : Prop :=
  0 < cl ∧ |(rho - d) / cl| ≤ bmax

instance (rho d cl bmax : ℚ) : Decidable (ClockBiasCheck rho d cl bmax) := by
  unfold ClockBiasCheck; infer_instance

/-- A verified `clock-bias` certificate. -/
structure VerifiedClockBias where
  /-- Range read (m). -/
  rho : ℚ
  /-- Known true distance (m). -/
  d : ℚ
  /-- Speed of the signal (m/s). -/
  cl : ℚ
  /-- Largest clock error claimed (s). -/
  bmax : ℚ
  /-- **Proof** of the check. -/
  ok : ClockBiasCheck rho d cl bmax

/-- **Every clock error that explains the reading is at most the claim.** -/
theorem VerifiedClockBias.bias_le (V : VerifiedClockBias) {b : ℚ}
    (h : Satellite.IsPseudorange V.cl b V.d V.rho) : |b| ≤ V.bmax := by
  rw [h.bias V.ok.1.ne']
  exact V.ok.2

/-- Validate a raw `clock-bias` certificate. -/
def verifyClockBias (c : ClockBiasLit) : Except String VerifiedClockBias := do
  unless c.kind = "clock-bias" do
    throw s!"kind: expected \"clock-bias\", got \"{c.kind}\""
  checkVector "data" #[c.pseudorange, c.distance, c.lightSpeed, c.maxBias] 4
  let rho := c.pseudorange.toRat
  let d := c.distance.toRat
  let cl := c.lightSpeed.toRat
  let bmax := c.maxBias.toRat
  if h : ClockBiasCheck rho d cl bmax then
    pure ⟨rho, d, cl, bmax, h⟩
  else
    unless decide (0 < cl) do throw "lightSpeed: must be positive"
    throw s!"clock: an error of {showShort ((rho - d) / cl)} s, larger than the {showShort bmax} s \
      claimed"

/-- Parse a JSON string and `verifyClockBias` it. -/
def verifyClockBiasJson (s : String) : Except String VerifiedClockBias := do
  let j ← Json.parse s
  let c ← fromJson? (α := ClockBiasLit) j
  verifyClockBias c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticClockBias

open Lean Englib.Cert

/-- Checks `clock-bias` certificates. -/
def checkClockBias : KindCheck := .simple fun contents => do
  let V ← verifyClockBiasJson contents
  pure ("bias-ok",
    s!"  ({showShort ((V.rho - V.d) / V.cl)} s; ",
    ["the reading corrected for the atmosphere and the satellite clock",
      "the true distance from known positions of satellite and receiver"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "clock-bias", check := checkClockBias }]

end Englib.Cert.Kinds.GeomaticClockBias
