/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electronics.CurrentLoop.Defs

/-!
# Current loop load certificates (JSON)

A `loop-load` certificate claims that a 4–20 mA loop can drive its full-scale current through the
loop resistance (`Englib.Electronics.CurrentLoop`): the largest resistance is `(Vs − Vmin) / I₁`,
for the supply `Vs`, the least voltage the transmitter needs `Vmin` and the full-scale current `I₁`.

```json
{ "kind": "loop-load", "supply": {...}, "minVoltage": {...}, "fullCurrent": {...}, "loop": {...} }
```

Units: V, mA, kΩ.

## Main definitions

* `Cert.LoopLoadLit`, `Cert.VerifiedLoopLoad`, `Cert.verifyLoopLoadJson`.

## Main statements

* `Cert.VerifiedLoopLoad.drop_le` (in `Englib.Cert.Electronics.LoopLoad.Meaning`): **the loop drops
  at most what the supply leaves the
  transmitter**.

## Tags

certificate, JSON, 4-20 mA, current loop, loop resistance
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LoopLoadLit where
  /-- Must be `"loop-load"`. -/
  kind : String
  /-- Supply voltage (V). -/
  supply : RatLit
  /-- Least transmitter voltage (V). -/
  minVoltage : RatLit
  /-- Full-scale current (mA). -/
  fullCurrent : RatLit
  /-- Loop resistance (kΩ). -/
  loop : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive current and the loop at most the largest load. -/
def LoopLoadCheck (Vs Vmin I1 R : Rat) : Prop :=
  0 < I1 ∧ R ≤ CurrentLoop.maxLoadQ Vs Vmin I1

instance (Vs Vmin I1 R : Rat) : Decidable (LoopLoadCheck Vs Vmin I1 R) := by
  unfold LoopLoadCheck; infer_instance

/-- A verified `loop-load` certificate. -/
structure VerifiedLoopLoad where
  /-- Supply voltage (V). -/
  Vs : Rat
  /-- Least transmitter voltage (V). -/
  Vmin : Rat
  /-- Full-scale current (mA). -/
  I1 : Rat
  /-- Loop resistance (kΩ). -/
  R : Rat
  /-- **Proof** of the check. -/
  ok : LoopLoadCheck Vs Vmin I1 R
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("minVoltage", Vmin), ("loop", R)]

/-- Validate a raw `loop-load` certificate. -/
def verifyLoopLoad (cert : LoopLoadLit) : Except String VerifiedLoopLoad := do
  unless cert.kind = "loop-load" do
    throw s!"kind: expected \"loop-load\", got \"{cert.kind}\""
  checkVector "data" #[cert.supply, cert.minVoltage, cert.fullCurrent, cert.loop] 4
  let Vs := cert.supply.toRat
  let Vmin := cert.minVoltage.toRat
  let I1 := cert.fullCurrent.toRat
  let R := cert.loop.toRat
  let hs ← possible? [("minVoltage", Vmin), ("loop", R)]
  if hok : LoopLoadCheck Vs Vmin I1 R then
    pure ⟨Vs, Vmin, I1, R, hok, hs.down⟩
  else
    unless decide (0 < I1) do throw "fullCurrent: must be positive"
    throw s!"loop: {showShort R} kΩ, more than the \
      {showShort (CurrentLoop.maxLoadQ Vs Vmin I1)} kΩ \
      the supply can drive at {showShort I1} mA"

/-- `verifyLoopLoad` of a certificate's JSON value. -/
def verifyLoopLoadOfJson (j : Json) : Except String VerifiedLoopLoad := do
  let cert ← fromJson? (α := LoopLoadLit) j
  verifyLoopLoad cert

/-- Parse a JSON string and `verifyLoopLoad` it. -/
def verifyLoopLoadJson (s : String) : Except String VerifiedLoopLoad := do
  let j ← Json.parse s
  verifyLoopLoadOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectronicsLoopLoad

open Englib.Run Englib.Cert

/-- Checks `loop-load` certificates. -/
def checkLoopLoad : KindCheck := .json fun j => do
  let V ← verifyLoopLoadOfJson j
  pure ("load-ok",
    s!"  (largest {showShort (CurrentLoop.maxLoadQ V.Vs V.Vmin V.I1)} kΩ; ",
    ["the loop resistance includes wiring, receivers and barriers",
      "the full-scale current covers the over-range and alarm currents used"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "loop-load", check := checkLoopLoad }]

end Englib.Cert.Kinds.ElectronicsLoopLoad
