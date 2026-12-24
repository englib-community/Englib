/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.EnvironmentalBiotech.Lagoon.Defs

/-!
# Treatment lagoon certificates (JSON)

A `lagoon-outflow` certificate claims that a well-mixed treatment lagoon (or pond, or tank) brings
a pollutant down to a target, for a detention time and any longer one
(`Englib.EnvironmentalBiotech.Lagoon`): with first-order decay, the outflow is `C₀ / (1 + k τ)`.

```json
{ "kind": "lagoon-outflow", "inflow": {...}, "rate": {...}, "detention": {...}, "target": {...} }
```

Units: mg/L, 1/d, d, mg/L.

## Main definitions

* `Cert.LagoonLit`, `Cert.VerifiedLagoon`, `Cert.verifyLagoonJson`.

## Main statements

* `Cert.VerifiedLagoon.out_le` (in `Englib.Cert.EnvironmentalBiotech.Lagoon.Meaning`): **the outflow
  is at most the target**, for this detention time
  and any longer one.

## Tags

certificate, JSON, lagoon, wastewater, first-order decay
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LagoonLit where
  /-- Must be `"lagoon-outflow"`. -/
  kind : String
  /-- Inflow concentration (mg/L). -/
  inflow : RatLit
  /-- Decay rate (1/d). -/
  rate : RatLit
  /-- Detention time (d). -/
  detention : RatLit
  /-- Largest outflow claimed (mg/L). -/
  target : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the outflow at most the target. -/
def LagoonCheck (C0 k tau Ct : Rat) : Prop :=
  0 ≤ C0 ∧ 0 ≤ k ∧ 0 ≤ tau ∧ Lagoon.outQ C0 k tau ≤ Ct

instance (C0 k tau Ct : Rat) : Decidable (LagoonCheck C0 k tau Ct) := by
  unfold LagoonCheck; infer_instance

/-- A verified `lagoon-outflow` certificate. -/
structure VerifiedLagoon where
  /-- Inflow concentration (mg/L). -/
  C0 : Rat
  /-- Decay rate (1/d). -/
  k : Rat
  /-- Detention time (d). -/
  tau : Rat
  /-- Largest outflow claimed (mg/L). -/
  Ct : Rat
  /-- **Proof** of the check. -/
  ok : LagoonCheck C0 k tau Ct

/-- Validate a raw `lagoon-outflow` certificate. -/
def verifyLagoon (c : LagoonLit) : Except String VerifiedLagoon := do
  unless c.kind = "lagoon-outflow" do
    throw s!"kind: expected \"lagoon-outflow\", got \"{c.kind}\""
  checkVector "data" #[c.inflow, c.rate, c.detention, c.target] 4
  let C0 := c.inflow.toRat
  let k := c.rate.toRat
  let tau := c.detention.toRat
  let Ct := c.target.toRat
  if h : LagoonCheck C0 k tau Ct then
    pure ⟨C0, k, tau, Ct, h⟩
  else
    unless decide (0 ≤ C0 ∧ 0 ≤ k ∧ 0 ≤ tau) do
      throw "inflow, rate, detention: must not be negative"
    let got := Lagoon.outQ C0 k tau
    let need := if k = 0 ∨ Ct ≤ 0 then "" else
      s!" A detention of {showShort ((C0 / Ct - 1) / k)} days reaches it"
    throw s!"outflow: {showShort got} mg/L, above the target of {showShort Ct} mg/L\
      {beyondText got Ct}.{need}"

/-- `verifyLagoon` of a certificate's JSON value. -/
def verifyLagoonOfJson (j : Json) : Except String VerifiedLagoon := do
  let c ← fromJson? (α := LagoonLit) j
  verifyLagoon c

/-- Parse a JSON string and `verifyLagoon` it. -/
def verifyLagoonJson (s : String) : Except String VerifiedLagoon := do
  let j ← Json.parse s
  verifyLagoonOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechLagoon

open Englib.Run Englib.Cert

/-- Checks `lagoon-outflow` certificates. -/
def checkLagoon : KindCheck := .json fun j => do
  let V ← verifyLagoonOfJson j
  pure ("target-met",
    s!"  ({showShort (Lagoon.outQ V.C0 V.k V.tau)} mg/L out; ",
    ["one well-mixed tank with first-order decay: short-circuiting and cold weather lower k",
      "the decay rate measured for this waste and temperature"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "lagoon-outflow", check := checkLagoon }]

end Englib.Cert.Kinds.EnvironmentalBiotechLagoon
