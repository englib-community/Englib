/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Aerospace.Stagnation

/-!
# Stagnation temperature certificates (JSON)

A `stagnation-temperature` certificate claims that the air brought to rest on the nose or a
leading edge of a vehicle stays at or below a temperature (for example the limit of the skin
material), at the highest Mach number of the flight (`Englib.Aerospace.Stagnation`):

```json
{ "kind": "stagnation-temperature", "airTemperature": {...}, "gamma": {...}, "mach": {...},
  "maxTemperature": {...} }
```

Units: K, no unit (ratio of heat capacities, 1.4 for air at moderate temperatures), no unit, K.

## Main definitions

* `Cert.StagnationLit`, `Cert.VerifiedStagnation`, `Cert.verifyStagnationJson`.

## Main statements

* `Cert.VerifiedStagnation.temp_le`: **the stagnation temperature is at most the one claimed**,
  at the Mach number given and at every lower one.

## Tags

certificate, JSON, stagnation temperature, Mach number, aerodynamic heating
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure StagnationLit where
  /-- Must be `"stagnation-temperature"`. -/
  kind : String
  /-- Temperature of the air around the vehicle (K). -/
  airTemperature : RatLit
  /-- Ratio of heat capacities `γ`. -/
  gamma : RatLit
  /-- Highest Mach number of the flight. -/
  mach : RatLit
  /-- Highest temperature claimed (K). -/
  maxTemperature : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `T ≥ 0`, `γ ≥ 1`, `M ≥ 0` and the stagnation temperature at most the claim. -/
def StagnationCheck (T γ M Tmax : ℚ) : Prop :=
  0 ≤ T ∧ 1 ≤ γ ∧ 0 ≤ M ∧ Stagnation.temp T γ M ≤ Tmax

instance (T γ M Tmax : ℚ) : Decidable (StagnationCheck T γ M Tmax) := by
  unfold StagnationCheck; infer_instance

/-- A verified `stagnation-temperature` certificate. -/
structure VerifiedStagnation where
  /-- Air temperature (K). -/
  T : ℚ
  /-- Ratio of heat capacities. -/
  γ : ℚ
  /-- Highest Mach number. -/
  M : ℚ
  /-- Highest temperature claimed (K). -/
  Tmax : ℚ
  /-- **Proof** of the check. -/
  ok : StagnationCheck T γ M Tmax

/-- **The stagnation temperature is at most the one claimed**, at every Mach number from 0 to
the one given (perfect gas with constant `γ`). -/
theorem VerifiedStagnation.temp_le (V : VerifiedStagnation) {m : ℚ} (h0 : 0 ≤ m)
    (hm : m ≤ V.M) : Stagnation.temp V.T V.γ m ≤ V.Tmax :=
  (Stagnation.temp_mono V.ok.1 V.ok.2.1 h0 hm).trans V.ok.2.2.2

/-- Validate a raw `stagnation-temperature` certificate. -/
def verifyStagnation (c : StagnationLit) : Except String VerifiedStagnation := do
  unless c.kind = "stagnation-temperature" do
    throw s!"kind: expected \"stagnation-temperature\", got \"{c.kind}\""
  checkVector "data" #[c.airTemperature, c.gamma, c.mach, c.maxTemperature] 4
  let T := c.airTemperature.toRat
  let γ := c.gamma.toRat
  let M := c.mach.toRat
  let Tmax := c.maxTemperature.toRat
  if h : StagnationCheck T γ M Tmax then
    pure ⟨T, γ, M, Tmax, h⟩
  else
    unless decide (0 ≤ T) do throw "airTemperature: must not be negative (kelvin)"
    unless decide (1 ≤ γ) do throw "gamma: must be at least 1"
    unless decide (0 ≤ M) do throw "mach: must not be negative"
    let t0 := Stagnation.temp T γ M
    throw s!"temperature: the air stopped on the nose reaches {showShort t0} K at Mach \
      {showShort M}, above the {showShort Tmax} K claimed{beyondText t0 Tmax}"

/-- Parse a JSON string and `verifyStagnation` it. -/
def verifyStagnationJson (s : String) : Except String VerifiedStagnation := do
  let j ← Json.parse s
  let c ← fromJson? (α := StagnationLit) j
  verifyStagnation c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AerospaceStagnation

open Englib.Run Englib.Cert

/-- Checks `stagnation-temperature` certificates. -/
def checkStagnation : KindCheck := .simple fun contents => do
  let V ← verifyStagnationJson contents
  pure ("temperature-ok",
    s!"  ({showShort (Stagnation.temp V.T V.γ V.M)} K at Mach {showShort V.M}, " ++
      s!"{showShort V.Tmax} K allowed; ",
    ["perfect gas with constant γ (at very high speeds the air dissociates)",
      "the wall reaches at most the stagnation temperature; radiation cooling not counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "stagnation-temperature", check := checkStagnation }]

end Englib.Cert.Kinds.AerospaceStagnation
