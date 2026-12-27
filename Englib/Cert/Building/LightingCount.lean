/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Building.Lighting.Defs

/-!
# Lighting count certificates (JSON)

A `lighting-count` certificate claims that `N` luminaires give a room at least a mean illuminance,
and so do more (`Englib.Building.Lighting`, lumen method): the illuminance is `N Φ U M / A`. The
illuminance asked comes from the code or standard that applies, which the certificate carries.

```json
{ "kind": "lighting-count", "luminaires": 1, "flux": {...}, "utilisation": {...}, "maintenance":
  {...}, "area": {...}, "illuminance": {...} }
```

Units: lm per luminaire, m², lux; the utilisation and maintenance factors are fractions.

## Main definitions

* `Cert.LightingCountLit`, `Cert.VerifiedLightingCount`, `Cert.verifyLightingCountJson`.

## Main statements

* `Cert.VerifiedLightingCount.lit` (in `Englib.Cert.Building.LightingCount.Meaning`): **the
  luminaires give at least the illuminance claimed**.

## Tags

certificate, JSON, lighting, lumen method, illuminance
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LightingCountLit where
  /-- Must be `"lighting-count"`. -/
  kind : String
  /-- Number of luminaires. -/
  luminaires : Nat
  /-- Luminous flux of one luminaire (lm). -/
  flux : RatLit
  /-- Utilisation factor. -/
  utilisation : RatLit
  /-- Maintenance factor. -/
  maintenance : RatLit
  /-- Floor area (m²). -/
  area : RatLit
  /-- Smallest mean illuminance claimed (lux). -/
  illuminance : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive area and factors, and the illuminance at least the claim. -/
def LightingCountCheck (N : Nat) (phi U M A E : Rat) : Prop :=
  0 < A ∧ 0 < phi * U * M ∧ E ≤ Lighting.illuminance N phi U M A

instance (N : Nat) (phi U M A E : Rat) : Decidable (LightingCountCheck N phi U M A E) := by
  unfold LightingCountCheck; infer_instance

/-- A verified `lighting-count` certificate. -/
structure VerifiedLightingCount where
  /-- Number of luminaires. -/
  N : Nat
  /-- Luminous flux of one luminaire (lm). -/
  phi : Rat
  /-- Utilisation factor. -/
  U : Rat
  /-- Maintenance factor. -/
  M : Rat
  /-- Floor area (m²). -/
  A : Rat
  /-- Smallest mean illuminance claimed (lux). -/
  E : Rat
  /-- **Proof** of the check. -/
  ok : LightingCountCheck N phi U M A E
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("flux", phi), ("utilisation", U), ("area", A)] [("maintenance", M)]

/-- Validate a raw `lighting-count` certificate. -/
def verifyLightingCount (cert : LightingCountLit) : Except String VerifiedLightingCount := do
  unless cert.kind = "lighting-count" do
    throw s!"kind: expected \"lighting-count\", got \"{cert.kind}\""
  checkVector "data" #[cert.flux, cert.utilisation, cert.maintenance, cert.area, cert.illuminance] 5
  let N := cert.luminaires
  let phi := cert.flux.toRat
  let U := cert.utilisation.toRat
  let M := cert.maintenance.toRat
  let A := cert.area.toRat
  let E := cert.illuminance.toRat
  let hs ← possible? [("flux", phi), ("utilisation", U), ("area", A)] [("maintenance", M)]
  if hok : LightingCountCheck N phi U M A E then
    pure ⟨N, phi, U, M, A, E, hok, hs.down⟩
  else
    unless decide (0 < A) do throw "area: must be positive"
    unless decide (0 < phi * U * M) do
      throw "flux, utilisation, maintenance: their product must be positive"
    throw s!"illuminance: {showShort (Lighting.illuminance N phi U M A)} lux, less than the \
      {showShort E} claimed. {Lighting.countQ E A phi U M} luminaires give it"

/-- `verifyLightingCount` of a certificate's JSON value. -/
def verifyLightingCountOfJson (j : Json) : Except String VerifiedLightingCount := do
  let cert ← fromJson? (α := LightingCountLit) j
  verifyLightingCount cert

/-- Parse a JSON string and `verifyLightingCount` it. -/
def verifyLightingCountJson (s : String) : Except String VerifiedLightingCount := do
  let j ← Json.parse s
  verifyLightingCountOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BuildingLightingCount

open Englib.Run Englib.Cert

/-- Checks `lighting-count` certificates. -/
def checkLightingCount : KindCheck := .json fun j => do
  let V ← verifyLightingCountOfJson j
  pure ("lit",
    s!"  ({showShort (Lighting.illuminance V.N V.phi V.U V.M V.A)} lux; ",
    ["the lumen method gives a mean: uniformity and glare are other checks",
      "the illuminance asked comes from the code or standard that applies"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "lighting-count", check := checkLightingCount }]

end Englib.Cert.Kinds.BuildingLightingCount
