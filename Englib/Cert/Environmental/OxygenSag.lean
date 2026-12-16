/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Environmental.River
public import Englib.Core.Elementary.Exp

/-!
# River oxygen sag certificates (JSON)

An `oxygen-sag` certificate claims that, downstream of a discharge, the oxygen deficit of a river
stays at most a value at a given travel time (`Englib.Environmental.River`, Streeter–Phelps): with
deoxygenation `k`, reaeration `r`, the oxygen demand `L` and the initial deficit `D₀`, the deficit
is `k L / (r − k) (e^(−kt) − e^(−rt)) + D₀ e^(−rt)`. The checker bounds each exponential exactly.

```json
{ "kind": "oxygen-sag", "deoxygenation": {...}, "reaeration": {...}, "demand": {...},
  "initialDeficit": {...}, "time": {...}, "maxDeficit": {...} }
```

Units: 1/d for the rates, d for the time, mg/L for the demand and the deficits.

## Main definitions

* `Cert.OxygenSagLit`, `Cert.VerifiedOxygenSag`, `Cert.verifyOxygenSagJson`.

## Main statements

* `Cert.VerifiedOxygenSag.deficit_le`: **the deficit at the time given is at most the claim**.

## Tags

certificate, JSON, Streeter-Phelps, dissolved oxygen, river
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure OxygenSagLit where
  /-- Must be `"oxygen-sag"`. -/
  kind : String
  /-- Deoxygenation rate (1/d). -/
  deoxygenation : RatLit
  /-- Reaeration rate (1/d). -/
  reaeration : RatLit
  /-- Oxygen demand of the mixed water (mg/L). -/
  demand : RatLit
  /-- Deficit at the discharge (mg/L). -/
  initialDeficit : RatLit
  /-- Travel time to the point checked (d). -/
  time : RatLit
  /-- Largest deficit claimed (mg/L). -/
  maxDeficit : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `0 ≤ k < r`, physical data, and an upper bound of the deficit at most the claim. -/
def OxygenSagCheck (k r L D0 t Dmax : ℚ) : Prop :=
  0 ≤ k ∧ k < r ∧ 0 ≤ L ∧ 0 ≤ D0 ∧ 0 ≤ t ∧
    k * L / (r - k) * (ExpBounds.expHi (-(k * t)) - ExpBounds.expLo (-(r * t))) +
      D0 * ExpBounds.expHi (-(r * t)) ≤ Dmax

instance (k r L D0 t Dmax : ℚ) : Decidable (OxygenSagCheck k r L D0 t Dmax) := by
  unfold OxygenSagCheck; infer_instance

/-- A verified `oxygen-sag` certificate. -/
structure VerifiedOxygenSag where
  /-- Deoxygenation rate (1/d). -/
  k : ℚ
  /-- Reaeration rate (1/d). -/
  r : ℚ
  /-- Oxygen demand of the mixed water (mg/L). -/
  L : ℚ
  /-- Deficit at the discharge (mg/L). -/
  D0 : ℚ
  /-- Travel time to the point checked (d). -/
  t : ℚ
  /-- Largest deficit claimed (mg/L). -/
  Dmax : ℚ
  /-- **Proof** of the check. -/
  ok : OxygenSagCheck k r L D0 t Dmax

/-- **The deficit at the time given is at most the claim.** -/
theorem VerifiedOxygenSag.deficit_le (V : VerifiedOxygenSag) :
    River.deficit V.k V.r V.L V.D0 V.t ≤ V.Dmax := by
  obtain ⟨hk, hkr, hL, hD, -, h⟩ := V.ok
  have hk' : (0 : ℝ) ≤ V.k := by exact_mod_cast hk
  have hkr' : (V.k : ℝ) < V.r := by exact_mod_cast hkr
  have hL' : (0 : ℝ) ≤ V.L := by exact_mod_cast hL
  have hD' : (0 : ℝ) ≤ V.D0 := by exact_mod_cast hD
  have e1 := ExpBounds.le_expHi (-(V.k * V.t))
  have e2 := ExpBounds.expLo_le (-(V.r * V.t))
  have e3 := ExpBounds.le_expHi (-(V.r * V.t))
  have h' : ((V.k * V.L / (V.r - V.k) * (ExpBounds.expHi (-(V.k * V.t)) -
      ExpBounds.expLo (-(V.r * V.t))) + V.D0 * ExpBounds.expHi (-(V.r * V.t)) : ℚ) : ℝ) ≤
      (V.Dmax : ℝ) := by exact_mod_cast h
  push_cast at e1 e2 e3 h'
  have hA : (0 : ℝ) ≤ V.k * V.L / (V.r - V.k) :=
    div_nonneg (mul_nonneg hk' hL') (by linarith)
  unfold River.deficit
  refine le_trans ?_ h'
  gcongr

/-- Validate a raw `oxygen-sag` certificate. -/
def verifyOxygenSag (c : OxygenSagLit) : Except String VerifiedOxygenSag := do
  unless c.kind = "oxygen-sag" do
    throw s!"kind: expected \"oxygen-sag\", got \"{c.kind}\""
  checkVector "data" #[c.deoxygenation, c.reaeration, c.demand, c.initialDeficit, c.time,
    c.maxDeficit] 6
  let k := c.deoxygenation.toRat
  let r := c.reaeration.toRat
  let L := c.demand.toRat
  let D0 := c.initialDeficit.toRat
  let t := c.time.toRat
  let Dmax := c.maxDeficit.toRat
  if h : OxygenSagCheck k r L D0 t Dmax then
    pure ⟨k, r, L, D0, t, Dmax, h⟩
  else
    unless decide (0 ≤ k ∧ 0 ≤ L ∧ 0 ≤ D0 ∧ 0 ≤ t) do
      throw "deoxygenation, demand, initialDeficit, time: must not be negative"
    unless decide (k < r) do throw "reaeration: must be above the deoxygenation rate"
    let got := k * L / (r - k) * (ExpBounds.expLo (-(k * t)) - ExpBounds.expHi (-(r * t))) +
      D0 * ExpBounds.expLo (-(r * t))
    throw s!"deficit: at least {showShort got} mg/L after {showShort t} d, more than the \
      {showShort Dmax} mg/L claimed"

/-- Parse a JSON string and `verifyOxygenSag` it. -/
def verifyOxygenSagJson (s : String) : Except String VerifiedOxygenSag := do
  let j ← Json.parse s
  let c ← fromJson? (α := OxygenSagLit) j
  verifyOxygenSag c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalOxygenSag

open Englib.Run Englib.Cert

/-- Checks `oxygen-sag` certificates. -/
def checkOxygenSag : KindCheck := .simple fun contents => do
  let V ← verifyOxygenSagJson contents
  pure ("deficit-ok",
    s!"  (deficit at {showShort V.t} d; ",
    ["Streeter-Phelps: one discharge, steady flow, plug flow, first-order rates",
      "photosynthesis, sediment demand and other discharges are not counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "oxygen-sag", check := checkOxygenSag }]

end Englib.Cert.Kinds.EnvironmentalOxygenSag
