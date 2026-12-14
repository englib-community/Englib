/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Mechanical.Wind.Betz

/-!
# Wind turbine power plausibility certificates (JSON)

A `betz-limit` certificate claims that a power rating for a wind rotor is not above what an ideal
rotor can take (`Englib.Mechanical.Wind.Betz`): every ideal turbine of this area in this wind takes
at most `16/27 · ρ A v³ / 2`.

```json
{ "kind": "betz-limit", "density": {...}, "area": {...}, "wind": {...}, "power": {...} }
```

Units: kg/m³, m², m/s, W.

## Main definitions

* `Cert.BetzLimitLit`, `Cert.VerifiedBetzLimit`, `Cert.verifyBetzLimitJson`.

## Main statements

* `Cert.VerifiedBetzLimit.plausible`: **the claim is not above the Betz limit**.

## Tags

certificate, JSON, Betz limit, wind turbine, power
-/

@[expose] public section

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BetzLimitLit where
  /-- Must be `"betz-limit"`. -/
  kind : String
  /-- Air density (kg/m³). -/
  density : RatLit
  /-- Rotor area (m²). -/
  area : RatLit
  /-- Wind speed (m/s). -/
  wind : RatLit
  /-- Power claimed (W). -/
  power : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: the claim at most the Betz limit. -/
def BetzLimitCheck (rho A v P : ℚ) : Prop :=
  P ≤ 16 / 27 * (rho * A * v ^ 3 / 2)

instance (rho A v P : ℚ) : Decidable (BetzLimitCheck rho A v P) := by
  unfold BetzLimitCheck; infer_instance

/-- A verified `betz-limit` certificate. -/
structure VerifiedBetzLimit where
  /-- Air density (kg/m³). -/
  rho : ℚ
  /-- Rotor area (m²). -/
  A : ℚ
  /-- Wind speed (m/s). -/
  v : ℚ
  /-- Power claimed (W). -/
  P : ℚ
  /-- **Proof** of the check. -/
  ok : BetzLimitCheck rho A v P

/-- **The claim is not above the Betz limit**, which bounds every ideal turbine with these data. -/
theorem VerifiedBetzLimit.plausible (V : VerifiedBetzLimit) :
    V.P ≤ 16 / 27 * (V.rho * V.A * V.v ^ 3 / 2) ∧
      ∀ w : Wind.Turbine ℚ, w.density = V.rho → w.area = V.A → w.before = V.v →
        w.power ≤ 16 / 27 * (V.rho * V.A * V.v ^ 3 / 2) := by
  refine ⟨V.ok, fun w hd ha hb => ?_⟩
  have := w.power_le
  rwa [hd, ha, hb] at this

/-- Validate a raw `betz-limit` certificate. -/
def verifyBetzLimit (cert : BetzLimitLit) : Except String VerifiedBetzLimit := do
  unless cert.kind = "betz-limit" do
    throw s!"kind: expected \"betz-limit\", got \"{cert.kind}\""
  checkVector "data" #[cert.density, cert.area, cert.wind, cert.power] 4
  let rho := cert.density.toRat
  let A := cert.area.toRat
  let v := cert.wind.toRat
  let P := cert.power.toRat
  if hok : BetzLimitCheck rho A v P then
    pure ⟨rho, A, v, P, hok⟩
  else
    let lim := 16 / 27 * (rho * A * v ^ 3 / 2)
    throw s!"power: {showShort P} W claimed, above the Betz limit of {showShort lim} W\
      {beyondText P lim}"

/-- Parse a JSON string and `verifyBetzLimit` it. -/
def verifyBetzLimitJson (s : String) : Except String VerifiedBetzLimit := do
  let j ← Json.parse s
  let cert ← fromJson? (α := BetzLimitLit) j
  verifyBetzLimit cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalBetzLimit

open Lean Englib.Cert

/-- Checks `betz-limit` certificates. -/
def checkBetzLimit : KindCheck := .simple fun contents => do
  let V ← verifyBetzLimitJson contents
  pure ("plausible",
    s!"  (Betz limit {showShort (16 / 27 * (V.rho * V.A * V.v ^ 3 / 2))} W; ",
    ["an ideal rotor in uniform wind: real rotors stay well below the limit",
      "this check only refuses impossible claims; it does not certify the rating"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "betz-limit", check := checkBetzLimit }]

end Englib.Cert.Kinds.MechanicalBetzLimit
