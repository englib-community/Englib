/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.FluidThermal.Fluid.LapseRate

/-!
# Atmospheric stability certificates (JSON)

A `lapse-stability` certificate claims that a layer of dry air is stable: a lifted parcel is never
warmer than the air around it (`Englib.FluidThermal.Fluid.LapseRate`), exactly when the measured
lapse rate is at most the dry adiabatic one `g / cp`.

```json
{ "kind": "lapse-stability", "lapse": {...}, "gravity": {...}, "heatCapacity": {...} }
```

Units: K/m, m/s², J/(kg·K).

## Main definitions

* `Cert.LapseStabilityLit`, `Cert.VerifiedLapseStability`, `Cert.verifyLapseStabilityJson`.

## Main statements

* `Cert.VerifiedLapseStability.stable`: **a lifted parcel is never warmer than the air around
  it**.

## Tags

certificate, JSON, lapse rate, atmospheric stability, dispersion
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LapseStabilityLit where
  /-- Must be `"lapse-stability"`. -/
  kind : String
  /-- Measured lapse rate (K/m, cooling with height). -/
  lapse : RatLit
  /-- Acceleration of gravity (m/s²). -/
  gravity : RatLit
  /-- Heat capacity of air at constant pressure (J/(kg·K)). -/
  heatCapacity : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive heat capacity and the lapse rate at most `g / cp`. -/
def LapseStabilityCheck (G g cp : ℚ) : Prop :=
  0 < cp ∧ G ≤ LapseRate.dryAdiabatic g cp

instance (G g cp : ℚ) : Decidable (LapseStabilityCheck G g cp) := by
  unfold LapseStabilityCheck; infer_instance

/-- A verified `lapse-stability` certificate. -/
structure VerifiedLapseStability where
  /-- Measured lapse rate (K/m, cooling with height). -/
  G : ℚ
  /-- Acceleration of gravity (m/s²). -/
  g : ℚ
  /-- Heat capacity of air at constant pressure (J/(kg·K)). -/
  cp : ℚ
  /-- **Proof** of the check. -/
  ok : LapseStabilityCheck G g cp

/-- **A lifted parcel is never warmer than the air around it**, at every height above. -/
theorem VerifiedLapseStability.stable (V : VerifiedLapseStability) (T₀ : ℚ) {dz : ℚ} (hz : 0 < dz) :
    T₀ - LapseRate.dryAdiabatic V.g V.cp * dz ≤ T₀ - V.G * dz :=
  (LapseRate.stable_iff hz).2 V.ok.2

/-- Validate a raw `lapse-stability` certificate. -/
def verifyLapseStability (cert : LapseStabilityLit) : Except String VerifiedLapseStability := do
  unless cert.kind = "lapse-stability" do
    throw s!"kind: expected \"lapse-stability\", got \"{cert.kind}\""
  checkVector "data" #[cert.lapse, cert.gravity, cert.heatCapacity] 3
  let G := cert.lapse.toRat
  let g := cert.gravity.toRat
  let cp := cert.heatCapacity.toRat
  if hok : LapseStabilityCheck G g cp then
    pure ⟨G, g, cp, hok⟩
  else
    unless decide (0 < cp) do throw "heatCapacity: must be positive"
    throw s!"lapse: {showShort G} K/m, more than the dry adiabatic \
      {showShort (LapseRate.dryAdiabatic g cp)} K/m: a lifted parcel rises on its own"

/-- Parse a JSON string and `verifyLapseStability` it. -/
def verifyLapseStabilityJson (s : String) : Except String VerifiedLapseStability := do
  let j ← Json.parse s
  let cert ← fromJson? (α := LapseStabilityLit) j
  verifyLapseStability cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalLapseStability

open Englib.Run Englib.Cert

/-- Checks `lapse-stability` certificates. -/
def checkLapseStability : KindCheck := .simple fun contents => do
  let V ← verifyLapseStabilityJson contents
  pure ("stable",
    s!"  (dry adiabatic {showShort (LapseRate.dryAdiabatic V.g V.cp)} K/m; ",
    ["dry air: moisture that condenses lowers the parcel's lapse rate",
      "a uniform lapse rate across the layer checked"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "lapse-stability", check := checkLapseStability }]

end Englib.Cert.Kinds.FluidThermalLapseStability
