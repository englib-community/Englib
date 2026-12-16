/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Exp
public import Englib.EnvironmentalBiotech.Wetland

/-!
# Treatment wetland certificates (JSON)

A `wetland-outflow` certificate claims that a treatment wetland's outflow stays at most at a
concentration, and so for any larger wetland (`Englib.EnvironmentalBiotech.Wetland`): `C₀ e^(−k A /
Q)`, with the exponential bounded exactly.

```json
{ "kind": "wetland-outflow", "inflow": {...}, "rate": {...}, "area": {...}, "flow": {...},
  "maxOutflow": {...} }
```

Units: mg/L, m/day, m², m³/day.

## Main definitions

* `Cert.WetlandOutflowLit`, `Cert.VerifiedWetlandOutflow`, `Cert.verifyWetlandOutflowJson`.

## Main statements

* `Cert.VerifiedWetlandOutflow.clean`: **the outflow is at most the concentration claimed**.

## Tags

certificate, JSON, constructed wetland, first-order removal, wastewater
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure WetlandOutflowLit where
  /-- Must be `"wetland-outflow"`. -/
  kind : String
  /-- Inflow concentration. -/
  inflow : RatLit
  /-- Areal removal rate (m/day). -/
  rate : RatLit
  /-- Wetland area (m²). -/
  area : RatLit
  /-- Flow (m³/day). -/
  flow : RatLit
  /-- Largest outflow concentration claimed. -/
  maxOutflow : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the upper bound of the outflow at most the claim. -/
def WetlandOutflowCheck (C0 k A Q C : ℚ) : Prop :=
  0 ≤ C0 ∧ 0 ≤ k ∧ 0 < Q ∧ C0 * ExpBounds.expHi (-(k * A / Q)) ≤ C

instance (C0 k A Q C : ℚ) : Decidable (WetlandOutflowCheck C0 k A Q C) := by
  unfold WetlandOutflowCheck; infer_instance

/-- A verified `wetland-outflow` certificate. -/
structure VerifiedWetlandOutflow where
  /-- Inflow concentration. -/
  C0 : ℚ
  /-- Areal removal rate (m/day). -/
  k : ℚ
  /-- Wetland area (m²). -/
  A : ℚ
  /-- Flow (m³/day). -/
  Q : ℚ
  /-- Largest outflow concentration claimed. -/
  C : ℚ
  /-- **Proof** of the check. -/
  ok : WetlandOutflowCheck C0 k A Q C

/-- **The outflow is at most the concentration claimed**, and so for any larger wetland. -/
theorem VerifiedWetlandOutflow.clean (V : VerifiedWetlandOutflow) {A' : ℝ} (h : (V.A : ℝ) ≤ A') :
    Wetland.outflow V.C0 V.k A' V.Q ≤ V.C := by
  obtain ⟨hC0, hk, hQ, hle⟩ := V.ok
  have e := ExpBounds.le_expHi (-(V.k * V.A / V.Q))
  push_cast at e
  have hC0' : (0 : ℝ) ≤ V.C0 := by exact_mod_cast hC0
  have h2 : ((V.C0 * ExpBounds.expHi (-(V.k * V.A / V.Q)) : ℚ) : ℝ) ≤ (V.C : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  have h3 : Wetland.outflow V.C0 V.k V.A V.Q ≤ V.C := by
    unfold Wetland.outflow
    exact (mul_le_mul_of_nonneg_left e hC0').trans h2
  exact (Wetland.outflow_anti hC0' (by exact_mod_cast hk) (by exact_mod_cast hQ) h).trans h3

/-- Validate a raw `wetland-outflow` certificate. -/
def verifyWetlandOutflow (cert : WetlandOutflowLit) : Except String VerifiedWetlandOutflow := do
  unless cert.kind = "wetland-outflow" do
    throw s!"kind: expected \"wetland-outflow\", got \"{cert.kind}\""
  checkVector "data" #[cert.inflow, cert.rate, cert.area, cert.flow, cert.maxOutflow] 5
  let C0 := cert.inflow.toRat
  let k := cert.rate.toRat
  let A := cert.area.toRat
  let Q := cert.flow.toRat
  let C := cert.maxOutflow.toRat
  if hok : WetlandOutflowCheck C0 k A Q C then
    pure ⟨C0, k, A, Q, C, hok⟩
  else
    unless decide (0 ≤ C0 ∧ 0 ≤ k) do throw "inflow, rate: must not be negative"
    unless decide (0 < Q) do throw "flow: must be positive"
    throw s!"outflow: up to {showShort (C0 * ExpBounds.expHi (-(k * A / Q)))}, above the \
      {showShort C} claimed. A larger wetland lowers it"

/-- Parse a JSON string and `verifyWetlandOutflow` it. -/
def verifyWetlandOutflowJson (s : String) : Except String VerifiedWetlandOutflow := do
  let j ← Json.parse s
  let cert ← fromJson? (α := WetlandOutflowLit) j
  verifyWetlandOutflow cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechWetland

open Englib.Run Englib.Cert

/-- Checks `wetland-outflow` certificates. -/
def checkWetlandOutflow : KindCheck := .simple fun contents => do
  let V ← verifyWetlandOutflowJson contents
  pure ("clean",
    s!"  (outflow ≤ {showShort (V.C0 * ExpBounds.expHi (-(V.k * V.A / V.Q)))}; ",
    ["plug flow and first-order removal to zero: real wetlands keep a background level",
      "the rate fitted for this pollutant, climate and season by the design method used"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "wetland-outflow", check := checkWetlandOutflow }]

end Englib.Cert.Kinds.EnvironmentalBiotechWetland
