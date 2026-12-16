/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Materials.Piezo

/-!
# Piezoelectric stack certificates (JSON)

A `piezo-stroke` certificate claims that a stack of `n` piezoelectric layers moves at least a given
distance at a voltage, and so does any stack with more layers (`Englib.Materials.Piezo`): each layer
moves `d₃₃ V`, so the stack moves `n d₃₃ V`.

```json
{ "kind": "piezo-stroke", "layers": 1, "coefficient": {...}, "voltage": {...}, "minStroke": {...}
  }
```

Units: m/V for the coefficient, V, m.

## Main definitions

* `Cert.PiezoStrokeLit`, `Cert.VerifiedPiezoStroke`, `Cert.verifyPiezoStrokeJson`.

## Main statements

* `Cert.VerifiedPiezoStroke.stroke_ge`: **the stack moves at least the stroke claimed**.

## Tags

certificate, JSON, piezoelectric, actuator, stack
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PiezoStrokeLit where
  /-- Must be `"piezo-stroke"`. -/
  kind : String
  /-- Number of layers. -/
  layers : Nat
  /-- Piezoelectric coefficient `d₃₃` (m/V). -/
  coefficient : RatLit
  /-- Voltage across each layer (V). -/
  voltage : RatLit
  /-- Smallest stroke claimed (m). -/
  minStroke : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `0 ≤ d₃₃ V` and the stroke at least the claim. -/
def PiezoStrokeCheck (n : ℕ) (d Vv x : ℚ) : Prop :=
  0 ≤ d * Vv ∧ x ≤ Piezo.stroke n d Vv

instance (n : ℕ) (d Vv x : ℚ) : Decidable (PiezoStrokeCheck n d Vv x) := by
  unfold PiezoStrokeCheck; infer_instance

/-- A verified `piezo-stroke` certificate. -/
structure VerifiedPiezoStroke where
  /-- Number of layers. -/
  n : ℕ
  /-- Piezoelectric coefficient `d₃₃` (m/V). -/
  d : ℚ
  /-- Voltage across each layer (V). -/
  Vv : ℚ
  /-- Smallest stroke claimed (m). -/
  x : ℚ
  /-- **Proof** of the check. -/
  ok : PiezoStrokeCheck n d Vv x

/-- **The stack moves at least the stroke claimed**, and so does any stack with more layers. -/
theorem VerifiedPiezoStroke.stroke_ge (V : VerifiedPiezoStroke) {m : ℕ} (h : V.n ≤ m) :
    V.x ≤ Piezo.stroke m V.d V.Vv := by
  refine V.ok.2.trans ?_
  unfold Piezo.stroke
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) V.ok.1

/-- Validate a raw `piezo-stroke` certificate. -/
def verifyPiezoStroke (cert : PiezoStrokeLit) : Except String VerifiedPiezoStroke := do
  unless cert.kind = "piezo-stroke" do
    throw s!"kind: expected \"piezo-stroke\", got \"{cert.kind}\""
  checkVector "data" #[cert.coefficient, cert.voltage, cert.minStroke] 3
  let n := cert.layers
  let d := cert.coefficient.toRat
  let Vv := cert.voltage.toRat
  let x := cert.minStroke.toRat
  if hok : PiezoStrokeCheck n d Vv x then
    pure ⟨n, d, Vv, x, hok⟩
  else
    unless decide (0 ≤ d * Vv) do throw "coefficient, voltage: d33 V must not be negative"
    let got := Piezo.stroke n d Vv
    let need := if d * Vv ≤ 0 then "" else s!" {(x / (d * Vv)).ceil} layers reach it"
    throw s!"stroke: {showShort got} m, less than the {showShort x} m claimed.{need}"

/-- Parse a JSON string and `verifyPiezoStroke` it. -/
def verifyPiezoStrokeJson (s : String) : Except String VerifiedPiezoStroke := do
  let j ← Json.parse s
  let cert ← fromJson? (α := PiezoStrokeLit) j
  verifyPiezoStroke cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsPiezoStroke

open Englib.Run Englib.Cert

/-- Checks `piezo-stroke` certificates. -/
def checkPiezoStroke : KindCheck := .simple fun contents => do
  let V ← verifyPiezoStrokeJson contents
  pure ("stroke-ok",
    s!"  ({showShort (Piezo.stroke V.n V.d V.Vv)} m; ",
    ["free stroke: a load or a stiff mount reduces it",
      "d33 at this voltage and temperature; below the depolarising field"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "piezo-stroke", check := checkPiezoStroke }]

end Englib.Cert.Kinds.MaterialsPiezoStroke
