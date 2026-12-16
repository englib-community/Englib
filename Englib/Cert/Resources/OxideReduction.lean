/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Resources.Ellingham

/-!
# Oxide reduction certificates (JSON)

An `oxide-reduction` certificate claims that a reduction reaction (an oxide reduced by carbon or
hydrogen) can run at a temperature, and at any higher one (`Englib.Resources.Ellingham`): with `ΔG =
ΔH − T ΔS` and the entropy growing, it runs exactly from `T = ΔH / ΔS`.

```json
{ "kind": "oxide-reduction", "enthalpy": {...}, "entropy": {...}, "temperature": {...} }
```

Units: J/mol, J/(mol·K), K.

## Main definitions

* `Cert.OxideReductionLit`, `Cert.VerifiedOxideReduction`, `Cert.verifyOxideReductionJson`.

## Main statements

* `Cert.VerifiedOxideReduction.runs`: **the reaction can run** at this temperature and any
  higher one.

## Tags

certificate, JSON, Ellingham diagram, Gibbs energy, reduction
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure OxideReductionLit where
  /-- Must be `"oxide-reduction"`. -/
  kind : String
  /-- Enthalpy of reaction ΔH (J/mol). -/
  enthalpy : RatLit
  /-- Entropy of reaction ΔS (J/(mol·K)). -/
  entropy : RatLit
  /-- Temperature (K). -/
  temperature : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: the entropy grows and `ΔG ≤ 0` at the temperature. -/
def OxideReductionCheck (dH dS T : ℚ) : Prop :=
  0 < dS ∧ Ellingham.gibbs dH dS T ≤ 0

instance (dH dS T : ℚ) : Decidable (OxideReductionCheck dH dS T) := by
  unfold OxideReductionCheck; infer_instance

/-- A verified `oxide-reduction` certificate. -/
structure VerifiedOxideReduction where
  /-- Enthalpy of reaction ΔH (J/mol). -/
  dH : ℚ
  /-- Entropy of reaction ΔS (J/(mol·K)). -/
  dS : ℚ
  /-- Temperature (K). -/
  T : ℚ
  /-- **Proof** of the check. -/
  ok : OxideReductionCheck dH dS T

/-- **The reaction can run** at this temperature and any higher one. -/
theorem VerifiedOxideReduction.runs (V : VerifiedOxideReduction) {T' : ℚ} (h : V.T ≤ T') :
    Ellingham.gibbs V.dH V.dS T' ≤ 0 :=
  (Ellingham.runs_iff V.ok.1).2 (((Ellingham.runs_iff V.ok.1).1 V.ok.2).trans h)

/-- Validate a raw `oxide-reduction` certificate. -/
def verifyOxideReduction (cert : OxideReductionLit) : Except String VerifiedOxideReduction := do
  unless cert.kind = "oxide-reduction" do
    throw s!"kind: expected \"oxide-reduction\", got \"{cert.kind}\""
  checkVector "data" #[cert.enthalpy, cert.entropy, cert.temperature] 3
  let dH := cert.enthalpy.toRat
  let dS := cert.entropy.toRat
  let T := cert.temperature.toRat
  if hok : OxideReductionCheck dH dS T then
    pure ⟨dH, dS, T, hok⟩
  else
    unless decide (0 < dS) do throw "entropy: must be positive for this check"
    throw s!"reduction: ΔG = {showShort (Ellingham.gibbs dH dS T)} J/mol at {showShort T} K. It \
      runs from {showShort (Ellingham.minTemp dH dS)} K"

/-- Parse a JSON string and `verifyOxideReduction` it. -/
def verifyOxideReductionJson (s : String) : Except String VerifiedOxideReduction := do
  let j ← Json.parse s
  let cert ← fromJson? (α := OxideReductionLit) j
  verifyOxideReduction cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ResourcesOxideReduction

open Englib.Run Englib.Cert

/-- Checks `oxide-reduction` certificates. -/
def checkOxideReduction : KindCheck := .simple fun contents => do
  let V ← verifyOxideReductionJson contents
  pure ("runs",
    s!"  (from {showShort (Ellingham.minTemp V.dH V.dS)} K; ",
    ["ΔH and ΔS taken constant over the temperatures covered",
      "pure phases at standard pressure: thermodynamics says it can run, not how fast"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "oxide-reduction", check := checkOxideReduction }]

end Englib.Cert.Kinds.ResourcesOxideReduction
