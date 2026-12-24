/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.Similitude.Defs

/-!
# Froude scale model certificates (JSON)

A `froude-model` certificate claims that a scale model (of a ship, a spillway, a wave basin) runs at
the speed that keeps the Froude number of the full-size flow: with the length scale `s` (model over
full size), the model speed `v_m` satisfies `v_m² = s v_p²` (`Englib.OtherEngineering.Similitude`),
and times scale by `√s`.

```json
{ "kind": "froude-model", "scale": {...}, "fullSpeed": {...}, "modelSpeed": {...} }
```

Units: one speed unit for both speeds; the length scale has none.

## Main definitions

* `Cert.FroudeModelLit`, `Cert.VerifiedFroudeModel`, `Cert.verifyFroudeModelJson`.

## Main statements

* `Cert.VerifiedFroudeModel.same_froude` (in `Englib.Cert.OtherEngineering.FroudeModel.Meaning`):
  **the model has the Froude number of the full-size
  flow**.

## Tags

certificate, JSON, Froude number, scale model, similitude
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FroudeModelLit where
  /-- Must be `"froude-model"`. -/
  kind : String
  /-- Length scale, model over full size. -/
  scale : RatLit
  /-- Full-size speed. -/
  fullSpeed : RatLit
  /-- Model speed. -/
  modelSpeed : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive scale and `v_m² = s v_p²`. -/
def FroudeModelCheck (s vp vm : Rat) : Prop :=
  0 < s ∧ vm ^ 2 = s * vp ^ 2

instance (s vp vm : Rat) : Decidable (FroudeModelCheck s vp vm) := by
  unfold FroudeModelCheck; infer_instance

/-- A verified `froude-model` certificate. -/
structure VerifiedFroudeModel where
  /-- Length scale, model over full size. -/
  s : Rat
  /-- Full-size speed. -/
  vp : Rat
  /-- Model speed. -/
  vm : Rat
  /-- **Proof** of the check. -/
  ok : FroudeModelCheck s vp vm

/-- Validate a raw `froude-model` certificate. -/
def verifyFroudeModel (cert : FroudeModelLit) : Except String VerifiedFroudeModel := do
  unless cert.kind = "froude-model" do
    throw s!"kind: expected \"froude-model\", got \"{cert.kind}\""
  checkVector "data" #[cert.scale, cert.fullSpeed, cert.modelSpeed] 3
  let s := cert.scale.toRat
  let vp := cert.fullSpeed.toRat
  let vm := cert.modelSpeed.toRat
  if hok : FroudeModelCheck s vp vm then
    pure ⟨s, vp, vm, hok⟩
  else
    unless decide (0 < s) do throw "scale: must be positive"
    throw s!"model speed: its square is {showShort (vm ^ 2)}, not s vp² = {showShort (s * vp ^ 2)}"

/-- `verifyFroudeModel` of a certificate's JSON value. -/
def verifyFroudeModelOfJson (j : Json) : Except String VerifiedFroudeModel := do
  let cert ← fromJson? (α := FroudeModelLit) j
  verifyFroudeModel cert

/-- Parse a JSON string and `verifyFroudeModel` it. -/
def verifyFroudeModelJson (s : String) : Except String VerifiedFroudeModel := do
  let j ← Json.parse s
  verifyFroudeModelOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringFroudeModel

open Englib.Run Englib.Cert

/-- Checks `froude-model` certificates. -/
def checkFroudeModel : KindCheck := .json fun j => do
  let V ← verifyFroudeModelOfJson j
  pure ("similar",
    s!"  (model speed {showShort V.vm}; ",
    ["Froude similarity only: viscous (Reynolds) and surface tension effects do not scale",
      "the same fluid and gravity in model and full size"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "froude-model", check := checkFroudeModel }]

end Englib.Cert.Kinds.OtherEngineeringFroudeModel
