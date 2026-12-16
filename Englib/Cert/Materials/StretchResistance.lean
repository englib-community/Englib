/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Materials.Stretchable

/-!
# Stretchable conductor certificates (JSON)

A `stretch-resistance` certificate claims that a stretchable conductor (a printed trace on a
wearable) keeps its resistance at most a limit when stretched up to `s` times its length, at
constant volume (`Englib.Materials.Stretchable`): the resistance grows to `R₀ s²`.

```json
{ "kind": "stretch-resistance", "resistance": {...}, "stretch": {...}, "maxResistance": {...} }
```

Units: ohm; the stretch ratio has none.

## Main definitions

* `Cert.StretchResistanceLit`, `Cert.VerifiedStretchResistance`, `Cert.verifyStretchResistanceJson`.

## Main statements

* `Cert.VerifiedStretchResistance.resistance_le`: **the resistance stays at most the limit** for
  every stretch up to the one given.

## Tags

certificate, JSON, stretchable electronics, wearable, resistance
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure StretchResistanceLit where
  /-- Must be `"stretch-resistance"`. -/
  kind : String
  /-- Resistance unstretched (ohm). -/
  resistance : RatLit
  /-- Largest stretch ratio (length / original). -/
  stretch : RatLit
  /-- Largest resistance claimed (ohm). -/
  maxResistance : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and `R₀ s² ≤ R_max`. -/
def StretchResistanceCheck (R0 s Rmax : ℚ) : Prop :=
  0 ≤ R0 ∧ 0 ≤ s ∧ Stretchable.resistance R0 s ≤ Rmax

instance (R0 s Rmax : ℚ) : Decidable (StretchResistanceCheck R0 s Rmax) := by
  unfold StretchResistanceCheck; infer_instance

/-- A verified `stretch-resistance` certificate. -/
structure VerifiedStretchResistance where
  /-- Resistance unstretched (ohm). -/
  R0 : ℚ
  /-- Largest stretch ratio (length / original). -/
  s : ℚ
  /-- Largest resistance claimed (ohm). -/
  Rmax : ℚ
  /-- **Proof** of the check. -/
  ok : StretchResistanceCheck R0 s Rmax

/-- **The resistance stays at most the limit** for every stretch up to the one given. -/
theorem VerifiedStretchResistance.resistance_le (V : VerifiedStretchResistance) {t : ℚ} (h0 : 0 ≤ t)
    (h : t ≤ V.s) : Stretchable.resistance V.R0 t ≤ V.Rmax :=
  (Stretchable.resistance_mono V.ok.1 h0 h).trans V.ok.2.2

/-- Validate a raw `stretch-resistance` certificate. -/
def verifyStretchResistance (cert : StretchResistanceLit) :
    Except String VerifiedStretchResistance := do
  unless cert.kind = "stretch-resistance" do
    throw s!"kind: expected \"stretch-resistance\", got \"{cert.kind}\""
  checkVector "data" #[cert.resistance, cert.stretch, cert.maxResistance] 3
  let R0 := cert.resistance.toRat
  let s := cert.stretch.toRat
  let Rmax := cert.maxResistance.toRat
  if hok : StretchResistanceCheck R0 s Rmax then
    pure ⟨R0, s, Rmax, hok⟩
  else
    unless decide (0 ≤ R0 ∧ 0 ≤ s) do throw "resistance, stretch: must not be negative"
    let got := Stretchable.resistance R0 s
    throw s!"resistance: {showShort got} ohm at a stretch of {showShort s}, above the \
      {showShort Rmax} ohm claimed"

/-- Parse a JSON string and `verifyStretchResistance` it. -/
def verifyStretchResistanceJson (s : String) : Except String VerifiedStretchResistance := do
  let j ← Json.parse s
  let cert ← fromJson? (α := StretchResistanceLit) j
  verifyStretchResistance cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsStretchResistance

open Englib.Run Englib.Cert

/-- Checks `stretch-resistance` certificates. -/
def checkStretchResistance : KindCheck := .simple fun contents => do
  let V ← verifyStretchResistanceJson contents
  pure ("resistance-ok",
    s!"  ({showShort (Stretchable.resistance V.R0 V.s)} ohm; ",
    ["constant volume and resistivity: cracks and percolation in real inks raise it more",
      "fatigue under repeated stretching is another check"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "stretch-resistance", check := checkStretchResistance }]

end Englib.Cert.Kinds.MaterialsStretchResistance
