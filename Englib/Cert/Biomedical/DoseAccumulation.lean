/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.Pharmacokinetics

/-!
# Repeated dosing certificates (JSON)

A `dose-accumulation` certificate claims that repeated equal doses never raise the peak
concentration above a limit (`Englib.Biomedical.Pharmacokinetics`): with the rise `d` from one dose
and the fraction `r` left after one interval, every peak is at most `d / (1 − r)`.

```json
{ "kind": "dose-accumulation", "rise": {...}, "retained": {...}, "maxPeak": {...} }
```

Units: one concentration unit; the fraction has none.

## Main definitions

* `Cert.DoseAccumulationLit`, `Cert.VerifiedDoseAccumulation`, `Cert.verifyDoseAccumulationJson`.

## Main statements

* `Cert.VerifiedDoseAccumulation.peak_le`: **every peak, after any number of doses, is at most
  the claim**.

## Tags

certificate, JSON, pharmacokinetics, accumulation, dosing
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DoseAccumulationLit where
  /-- Must be `"dose-accumulation"`. -/
  kind : String
  /-- Rise of concentration from one dose. -/
  rise : RatLit
  /-- Fraction left after one interval. -/
  retained : RatLit
  /-- Highest peak claimed. -/
  maxPeak : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `0 ≤ d`, `0 ≤ r < 1` and the steady peak at most the claim. -/
def DoseAccumulationCheck (d r cmax : ℚ) : Prop :=
  0 ≤ d ∧ 0 ≤ r ∧ r < 1 ∧ d / (1 - r) ≤ cmax

instance (d r cmax : ℚ) : Decidable (DoseAccumulationCheck d r cmax) := by
  unfold DoseAccumulationCheck; infer_instance

/-- A verified `dose-accumulation` certificate. -/
structure VerifiedDoseAccumulation where
  /-- Rise of concentration from one dose. -/
  d : ℚ
  /-- Fraction left after one interval. -/
  r : ℚ
  /-- Highest peak claimed. -/
  cmax : ℚ
  /-- **Proof** of the check. -/
  ok : DoseAccumulationCheck d r cmax

/-- **Every peak, after any number of doses, is at most the claim.** -/
theorem VerifiedDoseAccumulation.peak_le (V : VerifiedDoseAccumulation) (n : ℕ) :
    Dosing.peak V.d V.r n ≤ V.cmax := by
  obtain ⟨hd, hr, hr1, h⟩ := V.ok
  exact (Dosing.peak_le hd hr hr1 n).trans h

/-- Validate a raw `dose-accumulation` certificate. -/
def verifyDoseAccumulation (cert : DoseAccumulationLit) :
    Except String VerifiedDoseAccumulation := do
  unless cert.kind = "dose-accumulation" do
    throw s!"kind: expected \"dose-accumulation\", got \"{cert.kind}\""
  checkVector "data" #[cert.rise, cert.retained, cert.maxPeak] 3
  let d := cert.rise.toRat
  let r := cert.retained.toRat
  let cmax := cert.maxPeak.toRat
  if hok : DoseAccumulationCheck d r cmax then
    pure ⟨d, r, cmax, hok⟩
  else
    unless decide (0 ≤ d) do throw "rise: must not be negative"
    unless decide (0 ≤ r ∧ r < 1) do throw "retained: must be at least 0 and below 1"
    throw s!"peak: up to {showShort (d / (1 - r))}, above the {showShort cmax} claimed"

/-- Parse a JSON string and `verifyDoseAccumulation` it. -/
def verifyDoseAccumulationJson (s : String) : Except String VerifiedDoseAccumulation := do
  let j ← Json.parse s
  let cert ← fromJson? (α := DoseAccumulationLit) j
  verifyDoseAccumulation cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalDoseAccumulation

open Englib.Run Englib.Cert

/-- Checks `dose-accumulation` certificates. -/
def checkDoseAccumulation : KindCheck := .simple fun contents => do
  let V ← verifyDoseAccumulationJson contents
  pure ("peak-ok",
    s!"  (steady peak {showShort (V.d / (1 - V.r))}; ",
    ["linear, one-compartment kinetics with instant absorption and equal intervals",
      "the limit comes from the drug's labelling or the prescriber, not from this check"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dose-accumulation", check := checkDoseAccumulation }]

end Englib.Cert.Kinds.BiomedicalDoseAccumulation
