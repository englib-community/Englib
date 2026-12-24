/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Sqrt.Defs

/-!
# True airspeed certificates (JSON)

A `true-airspeed` certificate claims that, flying at an equivalent airspeed `EAS` in air of density
`ρ`, the true airspeed stays at most a limit, and so in any denser air (`Englib.Aerospace.AirData`):
the true airspeed is `EAS √(ρ₀ / ρ)`. The checker works with squares, so no square root is rounded.

```json
{ "kind": "true-airspeed", "eas": {...}, "seaLevelDensity": {...}, "density": {...}, "maxTrue":
  {...} }
```

Units: one speed unit for the equivalent airspeed and the limit; one density unit for `ρ₀` (sea
level) and `ρ`.

## Main definitions

* `Cert.TrueAirspeedLit`, `Cert.VerifiedTrueAirspeed`, `Cert.verifyTrueAirspeedJson`.

## Main statements

* `Cert.VerifiedTrueAirspeed.tas_le` (in `Englib.Cert.Aerospace.TrueAirspeed.Meaning`): **the true
  airspeed is at most the limit**, at this
  density and in any denser air.

## Tags

certificate, JSON, true airspeed, equivalent airspeed, air density
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure TrueAirspeedLit where
  /-- Must be `"true-airspeed"`. -/
  kind : String
  /-- Equivalent airspeed. -/
  eas : RatLit
  /-- Density at sea level. -/
  seaLevelDensity : RatLit
  /-- Density where the aircraft flies. -/
  density : RatLit
  /-- Largest true airspeed claimed. -/
  maxTrue : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and `EAS² ρ₀ / ρ ≤ vₘₐₓ²`. -/
def TrueAirspeedCheck (eas rho0 rho vmax : Rat) : Prop :=
  0 ≤ eas ∧ 0 ≤ rho0 ∧ 0 < rho ∧ 0 ≤ vmax ∧ eas ^ 2 * rho0 / rho ≤ vmax ^ 2

instance (eas rho0 rho vmax : Rat) : Decidable (TrueAirspeedCheck eas rho0 rho vmax) := by
  unfold TrueAirspeedCheck; infer_instance

/-- A verified `true-airspeed` certificate. -/
structure VerifiedTrueAirspeed where
  /-- Equivalent airspeed. -/
  eas : Rat
  /-- Density at sea level. -/
  rho0 : Rat
  /-- Density where the aircraft flies. -/
  rho : Rat
  /-- Largest true airspeed claimed. -/
  vmax : Rat
  /-- **Proof** of the check. -/
  ok : TrueAirspeedCheck eas rho0 rho vmax

/-- Validate a raw `true-airspeed` certificate. -/
def verifyTrueAirspeed (c : TrueAirspeedLit) : Except String VerifiedTrueAirspeed := do
  unless c.kind = "true-airspeed" do
    throw s!"kind: expected \"true-airspeed\", got \"{c.kind}\""
  checkVector "data" #[c.eas, c.seaLevelDensity, c.density, c.maxTrue] 4
  let eas := c.eas.toRat
  let rho0 := c.seaLevelDensity.toRat
  let rho := c.density.toRat
  let vmax := c.maxTrue.toRat
  if h : TrueAirspeedCheck eas rho0 rho vmax then
    pure ⟨eas, rho0, rho, vmax, h⟩
  else
    unless decide (0 ≤ eas ∧ 0 ≤ rho0 ∧ 0 ≤ vmax) do
      throw "eas, seaLevelDensity, maxTrue: must not be negative"
    unless decide (0 < rho) do throw "density: must be positive"
    throw s!"true airspeed: about {showShort (SqrtBounds.lo (eas ^ 2 * rho0 / rho))}, above the \
      limit of {showShort vmax}. An equivalent airspeed of \
      {showShort (SqrtBounds.lo (vmax ^ 2 * rho / rho0))} keeps it"

/-- `verifyTrueAirspeed` of a certificate's JSON value. -/
def verifyTrueAirspeedOfJson (j : Json) : Except String VerifiedTrueAirspeed := do
  let c ← fromJson? (α := TrueAirspeedLit) j
  verifyTrueAirspeed c

/-- Parse a JSON string and `verifyTrueAirspeed` it. -/
def verifyTrueAirspeedJson (s : String) : Except String VerifiedTrueAirspeed := do
  let j ← Json.parse s
  verifyTrueAirspeedOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AerospaceTrueAirspeed

open Englib.Run Englib.Cert

/-- Checks `true-airspeed` certificates. -/
def checkTrueAirspeed : KindCheck := .json fun j => do
  let V ← verifyTrueAirspeedOfJson j
  pure ("within-limit",
    s!"  (at most {showShort (SqrtBounds.hi (V.eas ^ 2 * V.rho0 / V.rho))}; ",
    ["incompressible relation: at high Mach numbers use the compressible one",
      "the density from the measured pressure and temperature"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "true-airspeed", check := checkTrueAirspeed }]

end Englib.Cert.Kinds.AerospaceTrueAirspeed
