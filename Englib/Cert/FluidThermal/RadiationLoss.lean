/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Constants
public import Englib.FluidThermal.Heat.Radiation

/-!
# Radiation loss certificates (JSON)

A `radiation-loss` certificate claims that a hot surface loses at most a given heat flow by
radiation to cooler surroundings, and so at any lower surface temperature
(`Englib.FluidThermal.Heat.Radiation`): the net loss is `ε σ A (T₁⁴ − T₂⁴)`, with the exact
Stefan–Boltzmann constant `Constants.stefanBoltzmann`. The loss is linear in `σ`, so the checker
evaluates it at both rational bounds of `σ`.

```json
{ "kind": "radiation-loss", "emissivity": {...}, "area": {...}, "surface": {...}, "surroundings":
  {...}, "maxLoss": {...} }
```

Units: m², K, W.

## Main definitions

* `Cert.RadiationLossLit`, `Cert.VerifiedRadiationLoss`, `Cert.verifyRadiationLossJson`.

## Main statements

* `Cert.VerifiedRadiationLoss.loss_le`: **the surface loses at most the claim**, with the exact
  `σ`, at this temperature and any lower one.

## Tags

certificate, JSON, radiation, Stefan-Boltzmann, heat loss
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RadiationLossLit where
  /-- Must be `"radiation-loss"`. -/
  kind : String
  /-- Emissivity of the surface. -/
  emissivity : RatLit
  /-- Area (m²). -/
  area : RatLit
  /-- Temperature of the surface (K). -/
  surface : RatLit
  /-- Temperature of the surroundings (K). -/
  surroundings : RatLit
  /-- Largest heat loss claimed (W). -/
  maxLoss : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the net loss at most the claim at both bounds of `σ`. -/
def RadiationLossCheck (eps A T1 T2 Qmax : ℚ) : Prop :=
  0 ≤ eps ∧ 0 ≤ A ∧ 0 ≤ T1 ∧ Radiation.net eps Constants.stefanLo A T1 T2 ≤ Qmax ∧
    Radiation.net eps Constants.stefanHi A T1 T2 ≤ Qmax

instance (eps A T1 T2 Qmax : ℚ) : Decidable (RadiationLossCheck eps A T1 T2 Qmax) := by
  unfold RadiationLossCheck; infer_instance

/-- A verified `radiation-loss` certificate. -/
structure VerifiedRadiationLoss where
  /-- Emissivity of the surface. -/
  eps : ℚ
  /-- Area (m²). -/
  A : ℚ
  /-- Temperature of the surface (K). -/
  T1 : ℚ
  /-- Temperature of the surroundings (K). -/
  T2 : ℚ
  /-- Largest heat loss claimed (W). -/
  Qmax : ℚ
  /-- **Proof** of the check. -/
  ok : RadiationLossCheck eps A T1 T2 Qmax

/-- **The surface loses at most the claim** with the exact `σ`, at this temperature and any lower
one. -/
theorem VerifiedRadiationLoss.loss_le (V : VerifiedRadiationLoss) {T : ℝ} (h0 : 0 ≤ T)
    (h : T ≤ V.T1) : Radiation.net (V.eps : ℝ) Constants.stefanBoltzmann V.A T V.T2 ≤ V.Qmax := by
  obtain ⟨he, hA, -, hlo, hhi⟩ := V.ok
  unfold Radiation.net at hlo hhi ⊢
  have he' : (0 : ℝ) ≤ V.eps := by exact_mod_cast he
  have hA' : (0 : ℝ) ≤ V.A := by exact_mod_cast hA
  have hlo' : (V.eps : ℝ) * Constants.stefanLo * V.A * ((V.T1 : ℝ) ^ 4 - (V.T2 : ℝ) ^ 4) ≤ V.Qmax :=
    by exact_mod_cast hlo
  have hhi' : (V.eps : ℝ) * Constants.stefanHi * V.A * ((V.T1 : ℝ) ^ 4 - (V.T2 : ℝ) ^ 4) ≤ V.Qmax :=
    by exact_mod_cast hhi
  have s1 := Constants.stefanLo_lt
  have s2 := Constants.stefanBoltzmann_lt
  have hσ := Constants.stefanBoltzmann_pos
  have h4 : T ^ 4 ≤ (V.T1 : ℝ) ^ 4 := pow_le_pow_left₀ h0 h 4
  have step1 : (V.eps : ℝ) * Constants.stefanBoltzmann * V.A * (T ^ 4 - (V.T2 : ℝ) ^ 4) ≤
      V.eps * Constants.stefanBoltzmann * V.A * ((V.T1 : ℝ) ^ 4 - (V.T2 : ℝ) ^ 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine step1.trans ?_
  set c := (V.eps : ℝ) * V.A * ((V.T1 : ℝ) ^ 4 - (V.T2 : ℝ) ^ 4)
  have e0 : (V.eps : ℝ) * Constants.stefanBoltzmann * V.A * ((V.T1 : ℝ) ^ 4 - (V.T2 : ℝ) ^ 4) =
      c * Constants.stefanBoltzmann := by ring
  have e1 : (V.eps : ℝ) * Constants.stefanLo * V.A * ((V.T1 : ℝ) ^ 4 - (V.T2 : ℝ) ^ 4) =
      c * Constants.stefanLo := by ring
  have e2 : (V.eps : ℝ) * Constants.stefanHi * V.A * ((V.T1 : ℝ) ^ 4 - (V.T2 : ℝ) ^ 4) =
      c * Constants.stefanHi := by ring
  rw [e0]
  rw [e1] at hlo'
  rw [e2] at hhi'
  rcases le_total 0 c with hc | hc
  · exact (mul_le_mul_of_nonneg_left s2.le hc).trans hhi'
  · exact (mul_le_mul_of_nonpos_left s1.le hc).trans hlo'

/-- Validate a raw `radiation-loss` certificate. -/
def verifyRadiationLoss (cert : RadiationLossLit) : Except String VerifiedRadiationLoss := do
  unless cert.kind = "radiation-loss" do
    throw s!"kind: expected \"radiation-loss\", got \"{cert.kind}\""
  checkVector "data" #[cert.emissivity, cert.area, cert.surface, cert.surroundings, cert.maxLoss] 5
  let eps := cert.emissivity.toRat
  let A := cert.area.toRat
  let T1 := cert.surface.toRat
  let T2 := cert.surroundings.toRat
  let Qmax := cert.maxLoss.toRat
  if hok : RadiationLossCheck eps A T1 T2 Qmax then
    pure ⟨eps, A, T1, T2, Qmax, hok⟩
  else
    unless decide (0 ≤ eps ∧ 0 ≤ A ∧ 0 ≤ T1) do
      throw "emissivity, area, surface: must not be negative"
    let got := Radiation.net eps Constants.stefanHi A T1 T2
    throw s!"loss: up to {showShort got} W, above the {showShort Qmax} W \
      claimed{beyondText got Qmax}"

/-- Parse a JSON string and `verifyRadiationLoss` it. -/
def verifyRadiationLossJson (s : String) : Except String VerifiedRadiationLoss := do
  let j ← Json.parse s
  let cert ← fromJson? (α := RadiationLossLit) j
  verifyRadiationLoss cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalRadiationLoss

open Englib.Run Englib.Cert

/-- Checks `radiation-loss` certificates. -/
def checkRadiationLoss : KindCheck := .simple fun contents => do
  let V ← verifyRadiationLossJson contents
  pure ("loss-ok",
    s!"  ({showShort (Radiation.net V.eps Constants.stefanHi V.A V.T1 V.T2)} W; ",
    ["a grey surface seeing only large surroundings at one temperature",
      "convection is another heat loss, not counted here"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "radiation-loss", check := checkRadiationLoss }]

end Englib.Cert.Kinds.FluidThermalRadiationLoss
