/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Materials.SpaceCharge

/-!
# Space-charge-limited current certificates (JSON)

A `space-charge` certificate claims that a film carries at least a current density when the current
is limited by its own space charge (`Englib.Materials.SpaceCharge`, Mott–Gurney): the current is
`9/8 ε μ V² / L³`, and twice as thick a film carries eight times less.

```json
{ "kind": "space-charge", "permittivity": {...}, "mobility": {...}, "voltage": {...}, "thickness":
  {...}, "minCurrent": {...} }
```

Units: F/m, m²/(V·s), V, m, A/m².

## Main definitions

* `Cert.SpaceChargeLit`, `Cert.VerifiedSpaceCharge`, `Cert.verifySpaceChargeJson`.

## Main statements

* `Cert.VerifiedSpaceCharge.carries`: **the film carries at least the current claimed**.

## Tags

certificate, JSON, space-charge-limited current, mobility, thin film
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SpaceChargeLit where
  /-- Must be `"space-charge"`. -/
  kind : String
  /-- Permittivity of the film (F/m). -/
  permittivity : RatLit
  /-- Carrier mobility (m²/(V·s)). -/
  mobility : RatLit
  /-- Voltage (V). -/
  voltage : RatLit
  /-- Film thickness (m). -/
  thickness : RatLit
  /-- Smallest current density claimed (A/m²). -/
  minCurrent : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive thickness and the current at least the claim. -/
def SpaceChargeCheck (eps mu Vv L J : ℚ) : Prop :=
  0 < L ∧ J ≤ SpaceCharge.current eps mu Vv L

instance (eps mu Vv L J : ℚ) : Decidable (SpaceChargeCheck eps mu Vv L J) := by
  unfold SpaceChargeCheck; infer_instance

/-- A verified `space-charge` certificate. -/
structure VerifiedSpaceCharge where
  /-- Permittivity of the film (F/m). -/
  eps : ℚ
  /-- Carrier mobility (m²/(V·s)). -/
  mu : ℚ
  /-- Voltage (V). -/
  Vv : ℚ
  /-- Film thickness (m). -/
  L : ℚ
  /-- Smallest current density claimed (A/m²). -/
  J : ℚ
  /-- **Proof** of the check. -/
  ok : SpaceChargeCheck eps mu Vv L J

/-- **The film carries at least the current claimed**; the mobility read back is the one given. -/
theorem VerifiedSpaceCharge.carries (V : VerifiedSpaceCharge) (heps : V.eps ≠ 0) (hV : V.Vv ≠ 0) :
    V.J ≤ SpaceCharge.current V.eps V.mu V.Vv V.L ∧
      SpaceCharge.mobility (SpaceCharge.current V.eps V.mu V.Vv V.L) V.eps V.Vv V.L = V.mu :=
  ⟨V.ok.2, SpaceCharge.mobility_current heps hV V.ok.1.ne' V.mu⟩

/-- Validate a raw `space-charge` certificate. -/
def verifySpaceCharge (cert : SpaceChargeLit) : Except String VerifiedSpaceCharge := do
  unless cert.kind = "space-charge" do
    throw s!"kind: expected \"space-charge\", got \"{cert.kind}\""
  checkVector "data" #[cert.permittivity, cert.mobility, cert.voltage, cert.thickness,
    cert.minCurrent] 5
  let eps := cert.permittivity.toRat
  let mu := cert.mobility.toRat
  let Vv := cert.voltage.toRat
  let L := cert.thickness.toRat
  let J := cert.minCurrent.toRat
  if hok : SpaceChargeCheck eps mu Vv L J then
    pure ⟨eps, mu, Vv, L, J, hok⟩
  else
    unless decide (0 < L) do throw "thickness: must be positive"
    let got := SpaceCharge.current eps mu Vv L
    throw s!"current: {showShort got} A/m², less than the {showShort J} claimed{beyondText got J}"

/-- Parse a JSON string and `verifySpaceCharge` it. -/
def verifySpaceChargeJson (s : String) : Except String VerifiedSpaceCharge := do
  let j ← Json.parse s
  let cert ← fromJson? (α := SpaceChargeLit) j
  verifySpaceCharge cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsSpaceCharge

open Englib.Run Englib.Cert

/-- Checks `space-charge` certificates. -/
def checkSpaceCharge : KindCheck := .simple fun contents => do
  let V ← verifySpaceChargeJson contents
  pure ("current-ok",
    s!"  ({showShort (SpaceCharge.current V.eps V.mu V.Vv V.L)} A/m²; ",
    ["one carrier type, no traps, ohmic injection: traps lower the current",
      "the voltage after the built-in voltage is subtracted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "space-charge", check := checkSpaceCharge }]

end Englib.Cert.Kinds.MaterialsSpaceCharge
