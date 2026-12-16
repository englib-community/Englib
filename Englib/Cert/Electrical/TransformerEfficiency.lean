/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Sqrt
public import Englib.Electrical.Machines.Transformer

/-!
# Transformer efficiency certificates (JSON)

A `transformer-efficiency` certificate claims that a transformer is at least a given efficiency at a
load (`Englib.Electrical.Machines.Transformer`): with the rated power `S`, the iron losses `i` and
the copper losses `c` at full load, the efficiency at the load share `x` is `S x / (S x + i + c
x²)`, and it is highest where the copper losses equal the iron losses.

```json
{ "kind": "transformer-efficiency", "rated": {...}, "ironLoss": {...}, "copperLoss": {...},
  "load": {...}, "minEfficiency": {...} }
```

Units: kW for the power and the losses; the load share has none.

## Main definitions

* `Cert.TransformerEfficiencyLit`, `Cert.VerifiedTransformerEfficiency`,
  `Cert.verifyTransformerEfficiencyJson`.

## Main statements

* `Cert.VerifiedTransformerEfficiency.efficiency_ge`: **the efficiency is at least the claim**.

## Tags

certificate, JSON, transformer, efficiency, losses
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure TransformerEfficiencyLit where
  /-- Must be `"transformer-efficiency"`. -/
  kind : String
  /-- Rated power (kW). -/
  rated : RatLit
  /-- Iron (no-load) losses (kW). -/
  ironLoss : RatLit
  /-- Copper losses at full load (kW). -/
  copperLoss : RatLit
  /-- Load share. -/
  load : RatLit
  /-- Smallest efficiency claimed. -/
  minEfficiency : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive data and the efficiency at least the claim. -/
def TransformerEfficiencyCheck (S i cu x eta : ℚ) : Prop :=
  0 < S ∧ 0 < i ∧ 0 < cu ∧ 0 < x ∧ eta ≤ Transformer.efficiency S i cu x

instance (S i cu x eta : ℚ) : Decidable (TransformerEfficiencyCheck S i cu x eta) := by
  unfold TransformerEfficiencyCheck; infer_instance

/-- A verified `transformer-efficiency` certificate. -/
structure VerifiedTransformerEfficiency where
  /-- Rated power (kW). -/
  S : ℚ
  /-- Iron (no-load) losses (kW). -/
  i : ℚ
  /-- Copper losses at full load (kW). -/
  cu : ℚ
  /-- Load share. -/
  x : ℚ
  /-- Smallest efficiency claimed. -/
  eta : ℚ
  /-- **Proof** of the check. -/
  ok : TransformerEfficiencyCheck S i cu x eta

/-- **The efficiency is at least the claim**, and so is the efficiency at the best load `b`
(where `c b² = i`). -/
theorem VerifiedTransformerEfficiency.efficiency_ge (V : VerifiedTransformerEfficiency) {b : ℚ}
    (hb : 0 < b) (he : V.cu * b ^ 2 = V.i) :
    V.eta ≤ Transformer.efficiency V.S V.i V.cu V.x ∧
      V.eta ≤ Transformer.efficiency V.S V.i V.cu b := by
  obtain ⟨hS, hi, hc, hx, h⟩ := V.ok
  exact ⟨h, h.trans (Transformer.efficiency_le hS hi hc hx hb he)⟩

/-- Validate a raw `transformer-efficiency` certificate. -/
def verifyTransformerEfficiency (cert : TransformerEfficiencyLit) :
    Except String VerifiedTransformerEfficiency := do
  unless cert.kind = "transformer-efficiency" do
    throw s!"kind: expected \"transformer-efficiency\", got \"{cert.kind}\""
  checkVector "data" #[cert.rated, cert.ironLoss, cert.copperLoss, cert.load, cert.minEfficiency] 5
  let S := cert.rated.toRat
  let i := cert.ironLoss.toRat
  let cu := cert.copperLoss.toRat
  let x := cert.load.toRat
  let eta := cert.minEfficiency.toRat
  if hok : TransformerEfficiencyCheck S i cu x eta then
    pure ⟨S, i, cu, x, eta, hok⟩
  else
    unless decide (0 < S ∧ 0 < i ∧ 0 < cu ∧ 0 < x) do
      throw "rated, ironLoss, copperLoss, load: must be positive"
    let got := Transformer.efficiency S i cu x
    throw s!"efficiency: {showShort (got * 100)}% at {showShort (x * 100)}% load, less than the \
      {showShort (eta * 100)}% claimed. The best load is near \
      {showShort (SqrtBounds.lo (i / cu) * 100)}%"

/-- Parse a JSON string and `verifyTransformerEfficiency` it. -/
def verifyTransformerEfficiencyJson (s : String) : Except String VerifiedTransformerEfficiency := do
  let j ← Json.parse s
  let cert ← fromJson? (α := TransformerEfficiencyLit) j
  verifyTransformerEfficiency cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectricalTransformerEfficiency

open Englib.Run Englib.Cert

/-- Checks `transformer-efficiency` certificates. -/
def checkTransformerEfficiency : KindCheck := .simple fun contents => do
  let V ← verifyTransformerEfficiencyJson contents
  pure ("efficiency-ok",
    s!"  ({showShort (Transformer.efficiency V.S V.i V.cu V.x * 100)}%; ",
    ["unity power factor; the delivered power falls with the power factor",
      "losses measured in the standard tests at rated voltage and temperature"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "transformer-efficiency", check := checkTransformerEfficiency }]

end Englib.Cert.Kinds.ElectricalTransformerEfficiency
