/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Building.Lighting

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

* `Cert.VerifiedLightingCount.lit`: **the luminaires give at least the illuminance claimed**.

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
def LightingCountCheck (N : ℕ) (phi U M A E : ℚ) : Prop :=
  0 < A ∧ 0 < phi * U * M ∧ E ≤ Lighting.illuminance N phi U M A

instance (N : ℕ) (phi U M A E : ℚ) : Decidable (LightingCountCheck N phi U M A E) := by
  unfold LightingCountCheck; infer_instance

/-- A verified `lighting-count` certificate. -/
structure VerifiedLightingCount where
  /-- Number of luminaires. -/
  N : ℕ
  /-- Luminous flux of one luminaire (lm). -/
  phi : ℚ
  /-- Utilisation factor. -/
  U : ℚ
  /-- Maintenance factor. -/
  M : ℚ
  /-- Floor area (m²). -/
  A : ℚ
  /-- Smallest mean illuminance claimed (lux). -/
  E : ℚ
  /-- **Proof** of the check. -/
  ok : LightingCountCheck N phi U M A E

/-- **The luminaires give at least the illuminance claimed**, and so do more; the lumen method's
count is at most `N`. -/
theorem VerifiedLightingCount.lit (V : VerifiedLightingCount) {m : ℕ} (h : V.N ≤ m) :
    V.E ≤ Lighting.illuminance m V.phi V.U V.M V.A ∧
      Lighting.count V.E V.A V.phi V.U V.M ≤ V.N := by
  obtain ⟨hA, hF, hE⟩ := V.ok
  refine ⟨hE.trans ?_, Lighting.count_least hA hF hE⟩
  unfold Lighting.illuminance
  have hm : (V.N : ℚ) ≤ m := by exact_mod_cast h
  have : (V.N : ℚ) * V.phi * V.U * V.M = V.N * (V.phi * V.U * V.M) := by ring
  have : (m : ℚ) * V.phi * V.U * V.M = m * (V.phi * V.U * V.M) := by ring
  exact div_le_div_of_nonneg_right (by nlinarith) hA.le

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
  if hok : LightingCountCheck N phi U M A E then
    pure ⟨N, phi, U, M, A, E, hok⟩
  else
    unless decide (0 < A) do throw "area: must be positive"
    unless decide (0 < phi * U * M) do
      throw "flux, utilisation, maintenance: their product must be positive"
    throw s!"illuminance: {showShort (Lighting.illuminance N phi U M A)} lux, less than the \
      {showShort E} claimed. {Lighting.count E A phi U M} luminaires give it"

/-- Parse a JSON string and `verifyLightingCount` it. -/
def verifyLightingCountJson (s : String) : Except String VerifiedLightingCount := do
  let j ← Json.parse s
  let cert ← fromJson? (α := LightingCountLit) j
  verifyLightingCount cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BuildingLightingCount

open Englib.Run Englib.Cert

/-- Checks `lighting-count` certificates. -/
def checkLightingCount : KindCheck := .simple fun contents => do
  let V ← verifyLightingCountJson contents
  pure ("lit",
    s!"  ({showShort (Lighting.illuminance V.N V.phi V.U V.M V.A)} lux; ",
    ["the lumen method gives a mean: uniformity and glare are other checks",
      "the illuminance asked comes from the code or standard that applies"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "lighting-count", check := checkLightingCount }]

end Englib.Cert.Kinds.BuildingLightingCount
