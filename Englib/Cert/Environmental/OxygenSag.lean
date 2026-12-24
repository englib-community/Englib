/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Exp.Defs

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

* `Cert.VerifiedOxygenSag.deficit_le` (in `Englib.Cert.Environmental.OxygenSag.Meaning`): **the
  deficit at the time given is at most the claim**.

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
def OxygenSagCheck (k r L D0 t Dmax : Rat) : Prop :=
  0 ≤ k ∧ k < r ∧ 0 ≤ L ∧ 0 ≤ D0 ∧ 0 ≤ t ∧
    k * L / (r - k) * (ExpBounds.expHiQ (-(k * t)) - ExpBounds.expLoQ (-(r * t))) +
      D0 * ExpBounds.expHiQ (-(r * t)) ≤ Dmax

instance (k r L D0 t Dmax : Rat) : Decidable (OxygenSagCheck k r L D0 t Dmax) := by
  unfold OxygenSagCheck; infer_instance

/-- A verified `oxygen-sag` certificate. -/
structure VerifiedOxygenSag where
  /-- Deoxygenation rate (1/d). -/
  k : Rat
  /-- Reaeration rate (1/d). -/
  r : Rat
  /-- Oxygen demand of the mixed water (mg/L). -/
  L : Rat
  /-- Deficit at the discharge (mg/L). -/
  D0 : Rat
  /-- Travel time to the point checked (d). -/
  t : Rat
  /-- Largest deficit claimed (mg/L). -/
  Dmax : Rat
  /-- **Proof** of the check. -/
  ok : OxygenSagCheck k r L D0 t Dmax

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
    let got := k * L / (r - k) * (ExpBounds.expLoQ (-(k * t)) - ExpBounds.expHiQ (-(r * t))) +
      D0 * ExpBounds.expLoQ (-(r * t))
    throw s!"deficit: at least {showShort got} mg/L after {showShort t} d, more than the \
      {showShort Dmax} mg/L claimed"

/-- `verifyOxygenSag` of a certificate's JSON value. -/
def verifyOxygenSagOfJson (j : Json) : Except String VerifiedOxygenSag := do
  let c ← fromJson? (α := OxygenSagLit) j
  verifyOxygenSag c

/-- Parse a JSON string and `verifyOxygenSag` it. -/
def verifyOxygenSagJson (s : String) : Except String VerifiedOxygenSag := do
  let j ← Json.parse s
  verifyOxygenSagOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalOxygenSag

open Englib.Run Englib.Cert

/-- Checks `oxygen-sag` certificates. -/
def checkOxygenSag : KindCheck := .json fun j => do
  let V ← verifyOxygenSagOfJson j
  pure ("deficit-ok",
    s!"  (deficit at {showShort V.t} d; ",
    ["Streeter-Phelps: one discharge, steady flow, plug flow, first-order rates",
      "photosynthesis, sediment demand and other discharges are not counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "oxygen-sag", check := checkOxygenSag }]

end Englib.Cert.Kinds.EnvironmentalOxygenSag
