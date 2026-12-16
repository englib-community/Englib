/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Chemical.WaterTreatment

/-!
# Treatment train certificates (JSON)

A `treatment-train` certificate claims that stages of water treatment in series (coagulation,
filtration, disinfection) remove at least a given share of a contaminant
(`Englib.Chemical.WaterTreatment`): what passes is the product `∏ (1 − ηᵢ)` of what each stage lets
through, so the overall removal is `1 − ∏ (1 − ηᵢ)`:

```json
{ "kind": "treatment-train", "removals": [{...}, ...], "minRemoval": {...} }
```

Units: fractions.

## Main definitions

* `Cert.TreatmentTrainLit`, `Cert.VerifiedTreatmentTrain`, `Cert.verifyTreatmentTrainJson`.

## Main statements

* `Cert.VerifiedTreatmentTrain.removal_ge`: **the train removes at least the share claimed**, and
  the claim is at most the sum of the stage removals.

## Tags

certificate, JSON, water treatment, removal, log removal
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure TreatmentTrainLit where
  /-- Must be `"treatment-train"`. -/
  kind : String
  /-- Share removed by each stage. -/
  removals : Array RatLit
  /-- Smallest overall removal claimed. -/
  minRemoval : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: every stage removal between 0 and 1, and the overall removal at least the claim. -/
def TreatmentTrainCheck {n : ℕ} (η : Fin n → ℚ) (R : ℚ) : Prop :=
  (∀ i, 0 ≤ η i ∧ η i ≤ 1) ∧ R ≤ Treatment.removal η

instance {n : ℕ} (η : Fin n → ℚ) (R : ℚ) : Decidable (TreatmentTrainCheck η R) := by
  unfold TreatmentTrainCheck; infer_instance

/-- A verified `treatment-train` certificate. -/
structure VerifiedTreatmentTrain where
  /-- Number of stages. -/
  n : ℕ
  /-- Share removed by each stage. -/
  eta : Fin n → ℚ
  /-- Overall removal claimed. -/
  R : ℚ
  /-- **Proof** of the check. -/
  ok : TreatmentTrainCheck eta R

/-- **The train removes at least the share claimed**; the claim is at most the sum of the stage
removals (stages in series never remove more than the sum). -/
theorem VerifiedTreatmentTrain.removal_ge (V : VerifiedTreatmentTrain) :
    V.R ≤ Treatment.removal V.eta ∧ V.R ≤ ∑ i, V.eta i :=
  ⟨V.ok.2, V.ok.2.trans
    (Treatment.removal_le_sum (fun i => (V.ok.1 i).1) (fun i => (V.ok.1 i).2))⟩

/-- Validate a raw `treatment-train` certificate. -/
def verifyTreatmentTrain (c : TreatmentTrainLit) : Except String VerifiedTreatmentTrain := do
  unless c.kind = "treatment-train" do
    throw s!"kind: expected \"treatment-train\", got \"{c.kind}\""
  let n := c.removals.size
  if n = 0 then throw "removals: no stage given"
  checkVector "removals" c.removals n
  checkVector "minRemoval" #[c.minRemoval] 1
  let η : Fin n → ℚ := fun i => vecEntry c.removals i
  let R := c.minRemoval.toRat
  if h : TreatmentTrainCheck η R then pure ⟨n, η, R, h⟩
  else
    unless decide (∀ i, 0 ≤ η i ∧ η i ≤ 1) do
      throw "removals: every stage removal must be between 0 and 1"
    let got := Treatment.removal η
    throw s!"removal: the {n} stages remove {showShort (got * 100)}%, less than the \
      {showShort (R * 100)}% claimed. {showShort (Treatment.passing η * 100)}% passes, and at \
      most {showShort ((1 - R) * 100)}% may"

/-- Parse a JSON string and `verifyTreatmentTrain` it. -/
def verifyTreatmentTrainJson (s : String) : Except String VerifiedTreatmentTrain := do
  let j ← Json.parse s
  let c ← fromJson? (α := TreatmentTrainLit) j
  verifyTreatmentTrain c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ChemicalTreatmentTrain

open Englib.Run Englib.Cert

/-- Checks `treatment-train` certificates. -/
def checkTreatmentTrain : KindCheck := .simple fun contents => do
  let V ← verifyTreatmentTrainJson contents
  pure ("removal-ok",
    s!"  ({showShort (Treatment.removal V.eta * 100)}% over {V.n} stages; ",
    ["stages act independently: each removal measured on the water it receives",
      "the removal or log credit each stage may claim comes from the rules that apply"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "treatment-train", check := checkTreatmentTrain }]

end Englib.Cert.Kinds.ChemicalTreatmentTrain
