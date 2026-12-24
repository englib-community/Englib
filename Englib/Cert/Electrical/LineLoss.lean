/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic

/-!
# Line loss certificates (JSON)

A `line-loss` certificate claims that a line delivering active and reactive power at a voltage loses
at most a power (`Englib.Electrical.Power.Line`): the loss is `R (P² + Q²) / V²`, exactly, and falls
at a higher voltage.

```json
{ "kind": "line-loss", "resistance": {...}, "active": {...}, "reactive": {...}, "voltage": {...},
  "maxLoss": {...} }
```

Units: ohm, W, var, V (or one consistent per-phase or per-unit set).

## Main definitions

* `Cert.LineLossLit`, `Cert.VerifiedLineLoss`, `Cert.verifyLineLossJson`.

## Main statements

* `Cert.VerifiedLineLoss.loss_le` (in `Englib.Cert.Electrical.LineLoss.Meaning`): **the line loses
  at most the power claimed**.

## Tags

certificate, JSON, power line, losses, reactive power
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LineLossLit where
  /-- Must be `"line-loss"`. -/
  kind : String
  /-- Line resistance (ohm). -/
  resistance : RatLit
  /-- Active power received (W). -/
  active : RatLit
  /-- Reactive power received (var). -/
  reactive : RatLit
  /-- Voltage received (V). -/
  voltage : RatLit
  /-- Largest loss claimed (W). -/
  maxLoss : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive voltage, a resistance not negative and the loss at most the claim. -/
def LineLossCheck (R P Qr Vr L : Rat) : Prop :=
  0 < Vr ∧ 0 ≤ R ∧ R * (P ^ 2 + Qr ^ 2) / Vr ^ 2 ≤ L

instance (R P Qr Vr L : Rat) : Decidable (LineLossCheck R P Qr Vr L) := by
  unfold LineLossCheck; infer_instance

/-- A verified `line-loss` certificate. -/
structure VerifiedLineLoss where
  /-- Line resistance (ohm). -/
  R : Rat
  /-- Active power received (W). -/
  P : Rat
  /-- Reactive power received (var). -/
  Qr : Rat
  /-- Voltage received (V). -/
  Vr : Rat
  /-- Largest loss claimed (W). -/
  L : Rat
  /-- **Proof** of the check. -/
  ok : LineLossCheck R P Qr Vr L

/-- Validate a raw `line-loss` certificate. -/
def verifyLineLoss (cert : LineLossLit) : Except String VerifiedLineLoss := do
  unless cert.kind = "line-loss" do
    throw s!"kind: expected \"line-loss\", got \"{cert.kind}\""
  checkVector "data" #[cert.resistance, cert.active, cert.reactive, cert.voltage, cert.maxLoss] 5
  let R := cert.resistance.toRat
  let P := cert.active.toRat
  let Qr := cert.reactive.toRat
  let Vr := cert.voltage.toRat
  let L := cert.maxLoss.toRat
  if hok : LineLossCheck R P Qr Vr L then
    pure ⟨R, P, Qr, Vr, L, hok⟩
  else
    unless decide (0 < Vr) do throw "voltage: must be positive"
    unless decide (0 ≤ R) do throw "resistance: must not be negative"
    let got := R * (P ^ 2 + Qr ^ 2) / Vr ^ 2
    throw s!"loss: {showShort got} W, more than the {showShort L} W claimed{beyondText got L}"

/-- `verifyLineLoss` of a certificate's JSON value. -/
def verifyLineLossOfJson (j : Json) : Except String VerifiedLineLoss := do
  let cert ← fromJson? (α := LineLossLit) j
  verifyLineLoss cert

/-- Parse a JSON string and `verifyLineLoss` it. -/
def verifyLineLossJson (s : String) : Except String VerifiedLineLoss := do
  let j ← Json.parse s
  verifyLineLossOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectricalLineLoss

open Englib.Run Englib.Cert

/-- Checks `line-loss` certificates. -/
def checkLineLoss : KindCheck := .json fun j => do
  let V ← verifyLineLossOfJson j
  pure ("loss-ok",
    s!"  (loss {showShort (V.R * (V.P ^ 2 + V.Qr ^ 2) / V.Vr ^ 2)} W; ",
    ["a short line (series resistance and reactance only); three phases add a factor",
      "the resistance at the working temperature"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "line-loss", check := checkLineLoss }]

end Englib.Cert.Kinds.ElectricalLineLoss
