/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Environmental.EnergyPayback.Defs

/-!
# Energy payback certificates (JSON)

An `energy-payback` certificate claims that a device (a solar panel, a wind turbine) pays back
the energy spent to make it within a given time, and returns at least a given multiple of it
over its life (`Englib.Environmental.EnergyPayback`):

```json
{ "kind": "energy-payback", "embodied": {...}, "yearly": {...}, "life": {...},
  "maxPayback": {...}, "minReturn": {...} }
```

Units: any one energy unit for the embodied energy and the yearly output; years; years; no unit.

## Main definitions

* `Cert.PaybackLit`, `Cert.VerifiedPayback`, `Cert.verifyPaybackJson`.

## Main statements

* `Cert.VerifiedPayback.payback_le`: **the payback time is at most the one claimed**.
* `Cert.VerifiedPayback.return_ge`: **the energy returned over the life is at least the multiple
  claimed**.

## Tags

certificate, JSON, energy payback, EROI, life cycle
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PaybackLit where
  /-- Must be `"energy-payback"`. -/
  kind : String
  /-- Energy spent to make, install and dismantle the device. -/
  embodied : RatLit
  /-- Energy produced a year (same unit). -/
  yearly : RatLit
  /-- Life (years). -/
  life : RatLit
  /-- Largest payback time claimed (years). -/
  maxPayback : RatLit
  /-- Smallest energy return claimed (a multiple of the embodied energy). -/
  minReturn : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive energies, payback and return as claimed. -/
def PaybackCheck (Ein Ey N P R : Rat) : Prop :=
  0 < Ein ∧ 0 < Ey ∧ EnergyPayback.paybackQ Ein Ey ≤ P ∧ R ≤ EnergyPayback.returnRatioQ Ein Ey N

instance (Ein Ey N P R : Rat) : Decidable (PaybackCheck Ein Ey N P R) := by
  unfold PaybackCheck; infer_instance

/-- A verified `energy-payback` certificate. -/
structure VerifiedPayback where
  /-- Embodied energy. -/
  Ein : Rat
  /-- Yearly output. -/
  Ey : Rat
  /-- Life (years). -/
  N : Rat
  /-- Payback claimed (years). -/
  P : Rat
  /-- Return claimed. -/
  R : Rat
  /-- **Proof** of the check. -/
  ok : PaybackCheck Ein Ey N P R

/-- **The payback time is at most the one claimed.** -/
theorem VerifiedPayback.payback_le (V : VerifiedPayback) :
    EnergyPayback.paybackQ V.Ein V.Ey ≤ V.P := V.ok.2.2.1

/-- **The energy returned over the life is at least the multiple claimed.** -/
theorem VerifiedPayback.return_ge (V : VerifiedPayback) :
    V.R ≤ EnergyPayback.returnRatioQ V.Ein V.Ey V.N := V.ok.2.2.2

/-- Validate a raw `energy-payback` certificate. -/
def verifyPayback (c : PaybackLit) : Except String VerifiedPayback := do
  unless c.kind = "energy-payback" do
    throw s!"kind: expected \"energy-payback\", got \"{c.kind}\""
  checkVector "data" #[c.embodied, c.yearly, c.life, c.maxPayback, c.minReturn] 5
  let Ein := c.embodied.toRat
  let Ey := c.yearly.toRat
  let N := c.life.toRat
  let P := c.maxPayback.toRat
  let R := c.minReturn.toRat
  if h : PaybackCheck Ein Ey N P R then
    pure ⟨Ein, Ey, N, P, R, h⟩
  else
    unless decide (0 < Ein ∧ 0 < Ey) do throw "embodied, yearly: must be positive"
    let pb := EnergyPayback.paybackQ Ein Ey
    unless decide (pb ≤ P) do
      throw s!"payback: {showShort pb} years, more than the {showShort P} claimed\
        {beyondText pb P}"
    let ret := EnergyPayback.returnRatioQ Ein Ey N
    throw s!"return: over {showShort N} years the device gives back {showShort ret} times the \
      energy it cost, less than the {showShort R} claimed{beyondText ret R}"

/-- `verifyPayback` of a certificate's JSON value. -/
def verifyPaybackOfJson (j : Json) : Except String VerifiedPayback := do
  let c ← fromJson? (α := PaybackLit) j
  verifyPayback c

/-- Parse a JSON string and `verifyPayback` it. -/
def verifyPaybackJson (s : String) : Except String VerifiedPayback := do
  let j ← Json.parse s
  verifyPaybackOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalEnergyPayback

open Englib.Run Englib.Cert

/-- Checks `energy-payback` certificates. -/
def checkPayback : KindCheck := .json fun j => do
  let V ← verifyPaybackOfJson j
  pure ("payback-ok",
    s!"  (payback {showShort (EnergyPayback.paybackQ V.Ein V.Ey)} years, return " ++
      s!"{showShort (EnergyPayback.returnRatioQ V.Ein V.Ey V.N)} over " ++
      s!"{showShort V.N} years; ",
    ["constant yearly output; ageing and recycling not included",
      "the embodied energy from a life cycle inventory"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "energy-payback", check := checkPayback }]

end Englib.Cert.Kinds.EnvironmentalEnergyPayback
