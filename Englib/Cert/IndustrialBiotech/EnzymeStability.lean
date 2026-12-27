/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Exp.Defs

/-!
# Enzyme stability certificates (JSON)

An `enzyme-activity` certificate claims that an enzyme keeps at least an activity after a time, and
at every earlier time (`Englib.IndustrialBiotech.EnzymeStability`): `A₀ e^(−k t)`, with the
exponential bounded exactly.

```json
{ "kind": "enzyme-activity", "initial": {...}, "rate": {...}, "time": {...}, "minActivity": {...}
  }
```

Units: activity units, 1/h, h.

## Main definitions

* `Cert.EnzymeActivityLit`, `Cert.VerifiedEnzymeActivity`, `Cert.verifyEnzymeActivityJson`.

## Main statements

* `Cert.VerifiedEnzymeActivity.keeps` (in `Englib.Cert.IndustrialBiotech.EnzymeStability.Meaning`):
  **the enzyme keeps at least the activity claimed**.

## Tags

certificate, JSON, enzyme, stability, inactivation
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure EnzymeActivityLit where
  /-- Must be `"enzyme-activity"`. -/
  kind : String
  /-- Initial activity. -/
  initial : RatLit
  /-- Inactivation rate (1/h). -/
  rate : RatLit
  /-- Time (h). -/
  time : RatLit
  /-- Smallest activity claimed. -/
  minActivity : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: data not negative and the lower bound of the activity at least the claim. -/
def EnzymeActivityCheck (A0 k t Amin : Rat) : Prop :=
  0 ≤ A0 ∧ 0 ≤ k ∧ Amin ≤ A0 * ExpBounds.expLoQ (-(k * t))

instance (A0 k t Amin : Rat) : Decidable (EnzymeActivityCheck A0 k t Amin) := by
  unfold EnzymeActivityCheck; infer_instance

/-- A verified `enzyme-activity` certificate. -/
structure VerifiedEnzymeActivity where
  /-- Initial activity. -/
  A0 : Rat
  /-- Inactivation rate (1/h). -/
  k : Rat
  /-- Time (h). -/
  t : Rat
  /-- Smallest activity claimed. -/
  Amin : Rat
  /-- **Proof** of the check. -/
  ok : EnzymeActivityCheck A0 k t Amin
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("time", t)]

/-- Validate a raw `enzyme-activity` certificate. -/
def verifyEnzymeActivity (cert : EnzymeActivityLit) : Except String VerifiedEnzymeActivity := do
  unless cert.kind = "enzyme-activity" do
    throw s!"kind: expected \"enzyme-activity\", got \"{cert.kind}\""
  checkVector "data" #[cert.initial, cert.rate, cert.time, cert.minActivity] 4
  let A0 := cert.initial.toRat
  let k := cert.rate.toRat
  let t := cert.time.toRat
  let Amin := cert.minActivity.toRat
  let hs ← possible? [("time", t)]
  if hok : EnzymeActivityCheck A0 k t Amin then
    pure ⟨A0, k, t, Amin, hok, hs.down⟩
  else
    unless decide (0 ≤ A0 ∧ 0 ≤ k) do throw "initial, rate: must not be negative"
    throw s!"activity: about {showShort (A0 * ExpBounds.expLoQ (-(k * t)))} left, less than the \
      {showShort Amin} claimed"

/-- `verifyEnzymeActivity` of a certificate's JSON value. -/
def verifyEnzymeActivityOfJson (j : Json) : Except String VerifiedEnzymeActivity := do
  let cert ← fromJson? (α := EnzymeActivityLit) j
  verifyEnzymeActivity cert

/-- Parse a JSON string and `verifyEnzymeActivity` it. -/
def verifyEnzymeActivityJson (s : String) : Except String VerifiedEnzymeActivity := do
  let j ← Json.parse s
  verifyEnzymeActivityOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechEnzymeStability

open Englib.Run Englib.Cert

/-- Checks `enzyme-activity` certificates. -/
def checkEnzymeActivity : KindCheck := .json fun j => do
  let V ← verifyEnzymeActivityOfJson j
  pure ("keeps",
    s!"  (activity ≥ {showShort (V.A0 * ExpBounds.expLoQ (-(V.k * V.t)))}; ",
    ["first-order inactivation at one temperature: many enzymes decay in phases",
      "the rate measured under the process conditions"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "enzyme-activity", check := checkEnzymeActivity }]

end Englib.Cert.Kinds.IndustrialBiotechEnzymeStability
