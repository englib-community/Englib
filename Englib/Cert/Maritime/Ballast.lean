/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Maritime.Submersible

/-!
# Submersible ballast certificates (JSON)

A `ballast-capacity` certificate claims that the ballast tanks of a submersible (a submarine, an
underwater vehicle) can make it hang still under water: the ballast needed, `ρ V − m`, is between 0
and the capacity, and in any less dense water it needs no more (`Englib.Maritime.Submersible`).

```json
{ "kind": "ballast-capacity", "waterDensity": {...}, "volume": {...}, "mass": {...}, "capacity":
  {...} }
```

Units: kg/m³, m³, kg.

## Main definitions

* `Cert.BallastLit`, `Cert.VerifiedBallast`, `Cert.verifyBallastJson`.

## Main statements

* `Cert.VerifiedBallast.hangs`: **the craft hangs still and the tanks hold the ballast**.

## Tags

certificate, JSON, submersible, ballast, buoyancy
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BallastLit where
  /-- Must be `"ballast-capacity"`. -/
  kind : String
  /-- Density of the water (kg/m³). -/
  waterDensity : RatLit
  /-- Displaced volume when submerged (m³). -/
  volume : RatLit
  /-- Mass without ballast (kg). -/
  mass : RatLit
  /-- Largest ballast the tanks hold (kg). -/
  capacity : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `0 ≤ V` and `0 ≤ ρ V − m ≤ B`. -/
def BallastCheck (rho V m B : ℚ) : Prop :=
  0 ≤ V ∧ 0 ≤ Submersible.ballast rho V m ∧ Submersible.ballast rho V m ≤ B

instance (rho V m B : ℚ) : Decidable (BallastCheck rho V m B) := by
  unfold BallastCheck; infer_instance

/-- A verified `ballast-capacity` certificate. -/
structure VerifiedBallast where
  /-- Density of the water (kg/m³). -/
  rho : ℚ
  /-- Displaced volume when submerged (m³). -/
  V : ℚ
  /-- Mass without ballast (kg). -/
  m : ℚ
  /-- Largest ballast the tanks hold (kg). -/
  B : ℚ
  /-- **Proof** of the check. -/
  ok : BallastCheck rho V m B

/-- **With the ballast needed the craft hangs still, and the tanks hold it**, in this water and in
any less dense water. -/
theorem VerifiedBallast.hangs (V : VerifiedBallast) {ρ : ℚ} (h : ρ ≤ V.rho) :
    V.m + Submersible.ballast V.rho V.V V.m = V.rho * V.V ∧ Submersible.ballast ρ V.V V.m ≤ V.B :=
  ⟨Submersible.neutral _ _ _, (Submersible.ballast_mono V.ok.1 h).trans V.ok.2.2⟩

/-- Validate a raw `ballast-capacity` certificate. -/
def verifyBallast (cert : BallastLit) : Except String VerifiedBallast := do
  unless cert.kind = "ballast-capacity" do
    throw s!"kind: expected \"ballast-capacity\", got \"{cert.kind}\""
  checkVector "data" #[cert.waterDensity, cert.volume, cert.mass, cert.capacity] 4
  let rho := cert.waterDensity.toRat
  let V := cert.volume.toRat
  let m := cert.mass.toRat
  let B := cert.capacity.toRat
  if hok : BallastCheck rho V m B then
    pure ⟨rho, V, m, B, hok⟩
  else
    unless decide (0 ≤ V) do throw "volume: must not be negative"
    let need := Submersible.ballast rho V m
    if need < 0 then
      throw s!"ballast: the craft is {showShort (-need)} kg too heavy to hang still, even with \
        empty tanks"
    throw s!"ballast: {showShort need} kg needed, more than the {showShort B} kg the tanks hold"

/-- Parse a JSON string and `verifyBallast` it. -/
def verifyBallastJson (s : String) : Except String VerifiedBallast := do
  let j ← Json.parse s
  let cert ← fromJson? (α := BallastLit) j
  verifyBallast cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaritimeBallast

open Englib.Run Englib.Cert

/-- Checks `ballast-capacity` certificates. -/
def checkBallast : KindCheck := .simple fun contents => do
  let V ← verifyBallastJson contents
  pure ("ballast-ok",
    s!"  ({showShort (Submersible.ballast V.rho V.V V.m)} kg needed; ",
    ["a rigid hull: compression at depth lowers the volume",
      "the densest water of the dive is the one given"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "ballast-capacity", check := checkBallast }]

end Englib.Cert.Kinds.MaritimeBallast
