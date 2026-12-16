/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Environmental.Landfill

/-!
# Landfill life certificates (JSON)

A `landfill-life` certificate claims that a landfill lasts at least a given number of years
(`Englib.Environmental.Landfill`): its volume `V` at the compacted density `ρ` takes
`V ρ / (W (1 − r))` years of waste `W` a year, of which a share `r` is recycled:

```json
{ "kind": "landfill-life", "volume": {...}, "density": {...}, "waste": {...},
  "recycled": {...}, "minYears": {...} }
```

Units: m³, t/m³, t per year, a fraction, years.

## Main definitions

* `Cert.LandfillLit`, `Cert.VerifiedLandfill`, `Cert.verifyLandfillJson`.

## Main statements

* `Cert.VerifiedLandfill.life_ge`: **the landfill lasts at least the years claimed**, with this
  share recycled or any larger one.

## Tags

certificate, JSON, landfill, waste, recycling
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LandfillLit where
  /-- Must be `"landfill-life"`. -/
  kind : String
  /-- Volume (m³). -/
  volume : RatLit
  /-- Compacted density (t/m³). -/
  density : RatLit
  /-- Waste a year (t). -/
  waste : RatLit
  /-- Share recycled. -/
  recycled : RatLit
  /-- Smallest life claimed (years). -/
  minYears : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data, a share recycled below 1, and the life at least the claim. -/
def LandfillCheck (V ρ W r N : ℚ) : Prop :=
  0 ≤ V * ρ ∧ 0 < W ∧ r < 1 ∧ N ≤ Landfill.life V ρ W r

instance (V ρ W r N : ℚ) : Decidable (LandfillCheck V ρ W r N) := by
  unfold LandfillCheck; infer_instance

/-- A verified `landfill-life` certificate. -/
structure VerifiedLandfill where
  /-- Volume (m³). -/
  V : ℚ
  /-- Density (t/m³). -/
  ρ : ℚ
  /-- Waste a year (t). -/
  W : ℚ
  /-- Share recycled. -/
  r : ℚ
  /-- Years claimed. -/
  N : ℚ
  /-- **Proof** of the check. -/
  ok : LandfillCheck V ρ W r N

/-- **The landfill lasts at least the years claimed**, with any share recycled from `r` up to
below 1. -/
theorem VerifiedLandfill.life_ge (C : VerifiedLandfill) {r' : ℚ} (h : C.r ≤ r') (h1 : r' < 1) :
    C.N ≤ Landfill.life C.V C.ρ C.W r' :=
  C.ok.2.2.2.trans (Landfill.life_mono C.ok.1 C.ok.2.1 h h1)

/-- Validate a raw `landfill-life` certificate. -/
def verifyLandfill (c : LandfillLit) : Except String VerifiedLandfill := do
  unless c.kind = "landfill-life" do
    throw s!"kind: expected \"landfill-life\", got \"{c.kind}\""
  checkVector "data" #[c.volume, c.density, c.waste, c.recycled, c.minYears] 5
  let V := c.volume.toRat
  let ρ := c.density.toRat
  let W := c.waste.toRat
  let r := c.recycled.toRat
  let N := c.minYears.toRat
  if h : LandfillCheck V ρ W r N then
    pure ⟨V, ρ, W, r, N, h⟩
  else
    unless decide (0 ≤ V * ρ) do throw "volume, density: must not be negative"
    unless decide (0 < W) do throw "waste: must be positive"
    unless decide (r < 1) do throw "recycled: must be below 1"
    let got := Landfill.life V ρ W r
    let need := 1 - V * ρ / (W * N)
    throw s!"life: the landfill fills in {showShort got} years, less than the {showShort N} \
      claimed{beyondText got N}. Recycling {showShort (need * 100)}% of the waste would make \
      it last that long"

/-- Parse a JSON string and `verifyLandfill` it. -/
def verifyLandfillJson (s : String) : Except String VerifiedLandfill := do
  let j ← Json.parse s
  let c ← fromJson? (α := LandfillLit) j
  verifyLandfill c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalLandfill

open Englib.Run Englib.Cert

/-- Checks `landfill-life` certificates. -/
def checkLandfill : KindCheck := .simple fun contents => do
  let C ← verifyLandfillJson contents
  pure ("life-ok",
    s!"  ({showShort (Landfill.life C.V C.ρ C.W C.r)} years, {showShort C.N} claimed; ",
    ["constant waste flow and compacted density", "cover soil and settlement not included"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "landfill-life", check := checkLandfill }]

end Englib.Cert.Kinds.EnvironmentalLandfill
