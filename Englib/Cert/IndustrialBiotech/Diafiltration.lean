/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Exp
public import Englib.IndustrialBiotech.Diafiltration

/-!
# Diafiltration certificates (JSON)

A `diafiltration` certificate claims that washing with a number of diavolumes leaves at most a
concentration of a small solute, and so with any more (`Englib.IndustrialBiotech.Diafiltration`):
`C₀ e^(−N s)`, with the exponential bounded exactly.

```json
{ "kind": "diafiltration", "initial": {...}, "diavolumes": {...}, "sieving": {...}, "maxLeft":
  {...} }
```

Units: concentration units; diavolumes and sieving have none.

## Main definitions

* `Cert.DiafiltrationLit`, `Cert.VerifiedDiafiltration`, `Cert.verifyDiafiltrationJson`.

## Main statements

* `Cert.VerifiedDiafiltration.washed`: **at most the concentration claimed is left**.

## Tags

certificate, JSON, diafiltration, ultrafiltration, buffer exchange
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DiafiltrationLit where
  /-- Must be `"diafiltration"`. -/
  kind : String
  /-- Initial concentration. -/
  initial : RatLit
  /-- Diavolumes. -/
  diavolumes : RatLit
  /-- Sieving coefficient. -/
  sieving : RatLit
  /-- Largest concentration claimed. -/
  maxLeft : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: data not negative and the upper bound of what is left at most the claim. -/
def DiafiltrationCheck (C0 N s C : ℚ) : Prop :=
  0 ≤ C0 ∧ 0 ≤ s ∧ C0 * ExpBounds.expHi (-(N * s)) ≤ C

instance (C0 N s C : ℚ) : Decidable (DiafiltrationCheck C0 N s C) := by
  unfold DiafiltrationCheck; infer_instance

/-- A verified `diafiltration` certificate. -/
structure VerifiedDiafiltration where
  /-- Initial concentration. -/
  C0 : ℚ
  /-- Diavolumes. -/
  N : ℚ
  /-- Sieving coefficient. -/
  s : ℚ
  /-- Largest concentration claimed. -/
  C : ℚ
  /-- **Proof** of the check. -/
  ok : DiafiltrationCheck C0 N s C

/-- **At most the concentration claimed is left**, and so after more diavolumes. -/
theorem VerifiedDiafiltration.washed (V : VerifiedDiafiltration) {N' : ℝ} (h : (V.N : ℝ) ≤ N') :
    Diafiltration.left V.C0 N' V.s ≤ V.C := by
  obtain ⟨hC0, hs, hle⟩ := V.ok
  have e := ExpBounds.le_expHi (-(V.N * V.s))
  push_cast at e
  have hC0' : (0 : ℝ) ≤ V.C0 := by exact_mod_cast hC0
  have h2 : ((V.C0 * ExpBounds.expHi (-(V.N * V.s)) : ℚ) : ℝ) ≤ (V.C : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  have h3 : Diafiltration.left V.C0 V.N V.s ≤ V.C := by
    unfold Diafiltration.left
    exact (mul_le_mul_of_nonneg_left e hC0').trans h2
  exact (Diafiltration.left_anti hC0' (by exact_mod_cast hs) h).trans h3

/-- Validate a raw `diafiltration` certificate. -/
def verifyDiafiltration (cert : DiafiltrationLit) : Except String VerifiedDiafiltration := do
  unless cert.kind = "diafiltration" do
    throw s!"kind: expected \"diafiltration\", got \"{cert.kind}\""
  checkVector "data" #[cert.initial, cert.diavolumes, cert.sieving, cert.maxLeft] 4
  let C0 := cert.initial.toRat
  let N := cert.diavolumes.toRat
  let s := cert.sieving.toRat
  let C := cert.maxLeft.toRat
  if hok : DiafiltrationCheck C0 N s C then
    pure ⟨C0, N, s, C, hok⟩
  else
    unless decide (0 ≤ C0 ∧ 0 ≤ s) do throw "initial, sieving: must not be negative"
    throw s!"left: up to {showShort (C0 * ExpBounds.expHi (-(N * s)))}, above the {showShort C} \
      claimed. More diavolumes lower it"

/-- Parse a JSON string and `verifyDiafiltration` it. -/
def verifyDiafiltrationJson (s : String) : Except String VerifiedDiafiltration := do
  let j ← Json.parse s
  let cert ← fromJson? (α := DiafiltrationLit) j
  verifyDiafiltration cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechDiafiltration

open Englib.Run Englib.Cert

/-- Checks `diafiltration` certificates. -/
def checkDiafiltration : KindCheck := .simple fun contents => do
  let V ← verifyDiafiltrationJson contents
  pure ("washed",
    s!"  (left ≤ {showShort (V.C0 * ExpBounds.expHi (-(V.N * V.s)))}; ",
    ["constant-volume diafiltration in a well-mixed tank with a constant sieving coefficient",
      "binding of the solute to the product slows the wash-out"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "diafiltration", check := checkDiafiltration }]

end Englib.Cert.Kinds.IndustrialBiotechDiafiltration
