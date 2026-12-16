/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.Dilution

/-!
# Indicator dilution certificates (JSON)

A `dye-dilution` certificate claims that a flow measured by indicator dilution (cardiac output,
the discharge of a river) is between two values (`Englib.Biomedical.Dilution`): a dose `m` is
injected, the concentration is sampled every `Δt` downstream, and the flow is `m / (Δt Σ cᵢ)`:

```json
{ "kind": "dye-dilution", "dose": {...}, "step": {...}, "samples": [{...}, ...],
  "minFlow": {...}, "maxFlow": {...} }
```

Units: mg, s, mg/L, L/s.

## Main definitions

* `Cert.DilutionLit`, `Cert.VerifiedDilution`, `Cert.verifyDilutionJson`.

## Main statements

* `Cert.VerifiedDilution.flow_mem`: **the flow is between the two values**.
* `Cert.VerifiedDilution.flow_le_of_ge`: samples at least as high give a flow at most the
  largest value (a sample missed or read low cannot make the flow look smaller).

## Implementation notes

The indicator is well mixed and fully counted: the recirculation tail must be removed before the
samples are written. Model only, **not medical advice**.

## Tags

certificate, JSON, indicator dilution, cardiac output, discharge
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DilutionLit where
  /-- Must be `"dye-dilution"`. -/
  kind : String
  /-- Indicator injected (mg). -/
  dose : RatLit
  /-- Time between samples (s). -/
  step : RatLit
  /-- Concentrations sampled (mg/L). -/
  samples : Array RatLit
  /-- Smallest flow claimed (L/s). -/
  minFlow : RatLit
  /-- Largest flow claimed (L/s). -/
  maxFlow : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data, a positive area and the flow between the two values. -/
def DilutionCheck {n : ℕ} (m Δt : ℚ) (c : Fin n → ℚ) (lo hi : ℚ) : Prop :=
  0 ≤ m ∧ 0 ≤ Δt ∧ 0 < Dilution.area Δt c ∧ lo ≤ Dilution.flow m Δt c ∧
    Dilution.flow m Δt c ≤ hi

instance {n : ℕ} (m Δt : ℚ) (c : Fin n → ℚ) (lo hi : ℚ) :
    Decidable (DilutionCheck m Δt c lo hi) := by
  unfold DilutionCheck; infer_instance

/-- A verified `dye-dilution` certificate. -/
structure VerifiedDilution where
  /-- Number of samples. -/
  n : ℕ
  /-- Dose (mg). -/
  m : ℚ
  /-- Step (s). -/
  Δt : ℚ
  /-- Samples (mg/L). -/
  c : Fin n → ℚ
  /-- Smallest flow (L/s). -/
  lo : ℚ
  /-- Largest flow (L/s). -/
  hi : ℚ
  /-- **Proof** of the check. -/
  ok : DilutionCheck m Δt c lo hi

/-- **The flow is between the two values.** -/
theorem VerifiedDilution.flow_mem (V : VerifiedDilution) :
    V.lo ≤ Dilution.flow V.m V.Δt V.c ∧ Dilution.flow V.m V.Δt V.c ≤ V.hi := V.ok.2.2.2

/-- **Samples at least as high give a flow at most the largest value.** -/
theorem VerifiedDilution.flow_le_of_ge (V : VerifiedDilution) {c' : Fin V.n → ℚ}
    (h : ∀ i, V.c i ≤ c' i) : Dilution.flow V.m V.Δt c' ≤ V.hi :=
  (Dilution.flow_anti V.ok.1 V.ok.2.1 V.ok.2.2.1 h).trans V.ok.2.2.2.2

/-- Validate a raw `dye-dilution` certificate. -/
def verifyDilution (c : DilutionLit) : Except String VerifiedDilution := do
  unless c.kind = "dye-dilution" do
    throw s!"kind: expected \"dye-dilution\", got \"{c.kind}\""
  let n := c.samples.size
  if n = 0 then throw "samples: no sample given"
  checkVector "samples" c.samples n
  checkVector "data" #[c.dose, c.step, c.minFlow, c.maxFlow] 4
  let s : Fin n → ℚ := fun i => vecEntry c.samples i
  let m := c.dose.toRat
  let Δt := c.step.toRat
  let lo := c.minFlow.toRat
  let hi := c.maxFlow.toRat
  if h : DilutionCheck m Δt s lo hi then pure ⟨n, m, Δt, s, lo, hi, h⟩
  else
    unless decide (0 ≤ m ∧ 0 ≤ Δt) do throw "dose, step: must not be negative"
    let a := Dilution.area Δt s
    unless decide (0 < a) do throw "samples: the area under the curve is not positive"
    let f := Dilution.flow m Δt s
    throw s!"flow: {showShort f} L/s ({showShort (f * 60)} L/min), outside {showShort lo} to \
      {showShort hi} L/s; the area under the curve is {showShort a} mg·s/L"

/-- Parse a JSON string and `verifyDilution` it. -/
def verifyDilutionJson (s : String) : Except String VerifiedDilution := do
  let j ← Json.parse s
  let c ← fromJson? (α := DilutionLit) j
  verifyDilution c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalDilution

open Englib.Run Englib.Cert

/-- Checks `dye-dilution` certificates. -/
def checkDilution : KindCheck := .simple fun contents => do
  let V ← verifyDilutionJson contents
  pure ("flow-in-range",
    s!"  ({showShort (Dilution.flow V.m V.Δt V.c)} L/s from {V.n} samples; ",
    ["the indicator well mixed and fully counted; recirculation removed",
      "a model only, not medical advice"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dye-dilution", check := checkDilution }]

end Englib.Cert.Kinds.BiomedicalDilution
