/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.BloodFlow

/-!
# Cardiac output certificates (JSON)

A `cardiac-output` certificate claims that the blood flow is at least a given value, from the oxygen
used and the oxygen contents of arterial and mixed venous blood (`Englib.Biomedical.BloodFlow`,
Fick): every flow that balances the oxygen is `use / (a − v)`. This is not medical advice.

```json
{ "kind": "cardiac-output", "oxygenUse": {...}, "arterial": {...}, "venous": {...}, "minFlow":
  {...} }
```

Units: mL O₂/min for the use; mL O₂ per L of blood for the contents; L/min for the flow.

## Main definitions

* `Cert.CardiacOutputLit`, `Cert.VerifiedCardiacOutput`, `Cert.verifyCardiacOutputJson`.

## Main statements

* `Cert.VerifiedCardiacOutput.flow_ge`: **every flow that balances the oxygen is at least the
  claim**.

## Tags

certificate, JSON, Fick principle, cardiac output, oxygen
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CardiacOutputLit where
  /-- Must be `"cardiac-output"`. -/
  kind : String
  /-- Oxygen used (mL/min). -/
  oxygenUse : RatLit
  /-- Arterial oxygen content (mL/L). -/
  arterial : RatLit
  /-- Mixed venous oxygen content (mL/L). -/
  venous : RatLit
  /-- Smallest flow claimed (L/min). -/
  minFlow : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: arterial content above venous and `use / (a − v)` at least the claim. -/
def CardiacOutputCheck (use ca cv Q : ℚ) : Prop :=
  cv < ca ∧ Q ≤ use / (ca - cv)

instance (use ca cv Q : ℚ) : Decidable (CardiacOutputCheck use ca cv Q) := by
  unfold CardiacOutputCheck; infer_instance

/-- A verified `cardiac-output` certificate. -/
structure VerifiedCardiacOutput where
  /-- Oxygen used (mL/min). -/
  use : ℚ
  /-- Arterial oxygen content (mL/L). -/
  ca : ℚ
  /-- Mixed venous oxygen content (mL/L). -/
  cv : ℚ
  /-- Smallest flow claimed (L/min). -/
  Q : ℚ
  /-- **Proof** of the check. -/
  ok : CardiacOutputCheck use ca cv Q

/-- **Every flow that balances the oxygen is at least the claim.** -/
theorem VerifiedCardiacOutput.flow_ge (V : VerifiedCardiacOutput) {F : ℚ}
    (h : F * V.ca = F * V.cv + V.use) : V.Q ≤ F := by
  rw [Blood.fick h (sub_ne_zero.2 V.ok.1.ne')]
  exact V.ok.2

/-- Validate a raw `cardiac-output` certificate. -/
def verifyCardiacOutput (c : CardiacOutputLit) : Except String VerifiedCardiacOutput := do
  unless c.kind = "cardiac-output" do
    throw s!"kind: expected \"cardiac-output\", got \"{c.kind}\""
  checkVector "data" #[c.oxygenUse, c.arterial, c.venous, c.minFlow] 4
  let use := c.oxygenUse.toRat
  let ca := c.arterial.toRat
  let cv := c.venous.toRat
  let Q := c.minFlow.toRat
  if h : CardiacOutputCheck use ca cv Q then
    pure ⟨use, ca, cv, Q, h⟩
  else
    unless decide (cv < ca) do throw "arterial: must be above the venous content"
    let got := use / (ca - cv)
    throw s!"flow: {showShort got} L/min, less than the {showShort Q} L/min claimed\
      {beyondText got Q}"

/-- Parse a JSON string and `verifyCardiacOutput` it. -/
def verifyCardiacOutputJson (s : String) : Except String VerifiedCardiacOutput := do
  let j ← Json.parse s
  let c ← fromJson? (α := CardiacOutputLit) j
  verifyCardiacOutput c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalCardiacOutput

open Englib.Run Englib.Cert

/-- Checks `cardiac-output` certificates. -/
def checkCardiacOutput : KindCheck := .simple fun contents => do
  let V ← verifyCardiacOutputJson contents
  pure ("flow-ok",
    s!"  ({showShort (V.use / (V.ca - V.cv))} L/min; ",
    ["steady state: oxygen use and contents measured together",
      "mixed venous blood sampled in the pulmonary artery; not medical advice"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cardiac-output", check := checkCardiacOutput }]

end Englib.Cert.Kinds.BiomedicalCardiacOutput
