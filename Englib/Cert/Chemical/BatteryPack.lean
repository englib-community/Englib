/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Chemical.BatteryPack

/-!
# Battery pack certificates (JSON)

A `battery-pack` certificate claims that a pack of `s` cells in series and `p` strings in parallel
holds at least an energy and runs at least a time at a current (`Englib.Chemical.BatteryPack`): the
energy is `s v · p c`, and the time `p c / I`.

```json
{ "kind": "battery-pack", "series": 1, "parallel": 1, "cellVoltage": {...}, "cellCapacity": {...},
  "current": {...}, "minEnergy": {...}, "minHours": {...} }
```

Units: V, Ah, A, Wh, hours.

## Main definitions

* `Cert.BatteryPackLit`, `Cert.VerifiedBatteryPack`, `Cert.verifyBatteryPackJson`.

## Main statements

* `Cert.VerifiedBatteryPack.holds`: **the pack holds the energy and runs the time claimed**.

## Tags

certificate, JSON, battery pack, energy, runtime
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BatteryPackLit where
  /-- Must be `"battery-pack"`. -/
  kind : String
  /-- Cells in series. -/
  series : Nat
  /-- Strings in parallel. -/
  parallel : Nat
  /-- Nominal voltage of one cell (V). -/
  cellVoltage : RatLit
  /-- Capacity of one cell (Ah). -/
  cellCapacity : RatLit
  /-- Current drawn (A). -/
  current : RatLit
  /-- Smallest energy claimed (Wh). -/
  minEnergy : RatLit
  /-- Shortest running time claimed (h). -/
  minHours : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive current, the energy and the time at least the claims. -/
def BatteryPackCheck (s p : ℕ) (v cap I E hrs : ℚ) : Prop :=
  0 < I ∧ E ≤ BatteryPack.energy s p v cap ∧ hrs ≤ BatteryPack.runtime p cap I

instance (s p : ℕ) (v cap I E hrs : ℚ) : Decidable (BatteryPackCheck s p v cap I E hrs) := by
  unfold BatteryPackCheck; infer_instance

/-- A verified `battery-pack` certificate. -/
structure VerifiedBatteryPack where
  /-- Cells in series. -/
  s : ℕ
  /-- Strings in parallel. -/
  p : ℕ
  /-- Nominal voltage of one cell (V). -/
  v : ℚ
  /-- Capacity of one cell (Ah). -/
  cap : ℚ
  /-- Current drawn (A). -/
  I : ℚ
  /-- Smallest energy claimed (Wh). -/
  E : ℚ
  /-- Shortest running time claimed (h). -/
  hrs : ℚ
  /-- **Proof** of the check. -/
  ok : BatteryPackCheck s p v cap I E hrs

/-- **The pack holds the energy and runs the time claimed**; the energy is the number of cells times
the energy of one. -/
theorem VerifiedBatteryPack.holds (V : VerifiedBatteryPack) :
    V.E ≤ ((V.s * V.p : ℕ) : ℚ) * (V.v * V.cap) ∧ V.hrs ≤ BatteryPack.runtime V.p V.cap V.I :=
  ⟨BatteryPack.energy_eq V.s V.p V.v V.cap ▸ V.ok.2.1, V.ok.2.2⟩

/-- Validate a raw `battery-pack` certificate. -/
def verifyBatteryPack (cert : BatteryPackLit) : Except String VerifiedBatteryPack := do
  unless cert.kind = "battery-pack" do
    throw s!"kind: expected \"battery-pack\", got \"{cert.kind}\""
  checkVector "data" #[cert.cellVoltage, cert.cellCapacity, cert.current, cert.minEnergy,
    cert.minHours] 5
  let s := cert.series
  let p := cert.parallel
  let v := cert.cellVoltage.toRat
  let cap := cert.cellCapacity.toRat
  let I := cert.current.toRat
  let E := cert.minEnergy.toRat
  let hrs := cert.minHours.toRat
  if hok : BatteryPackCheck s p v cap I E hrs then
    pure ⟨s, p, v, cap, I, E, hrs, hok⟩
  else
    unless decide (0 < I) do throw "current: must be positive"
    unless decide (E ≤ BatteryPack.energy s p v cap) do
      throw s!"energy: {showShort (BatteryPack.energy s p v cap)} Wh, less than the {showShort E} \
        claimed"
    throw s!"time: {showShort (BatteryPack.runtime p cap I)} h at {showShort I} A, less than the \
      {showShort hrs} h claimed"

/-- Parse a JSON string and `verifyBatteryPack` it. -/
def verifyBatteryPackJson (s : String) : Except String VerifiedBatteryPack := do
  let j ← Json.parse s
  let cert ← fromJson? (α := BatteryPackLit) j
  verifyBatteryPack cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ChemicalBatteryPack

open Englib.Run Englib.Cert

/-- Checks `battery-pack` certificates. -/
def checkBatteryPack : KindCheck := .simple fun contents => do
  let V ← verifyBatteryPackJson contents
  pure ("pack-ok",
    s!"  ({showShort (BatteryPack.energy V.s V.p V.v V.cap)} Wh; ",
    ["nominal voltage and capacity: both fall with the current, the temperature and age",
      "balanced cells; the usable share of the capacity is another check"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "battery-pack", check := checkBatteryPack }]

end Englib.Cert.Kinds.ChemicalBatteryPack
