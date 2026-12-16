/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.StrengthDuration

/-!
# Nerve stimulus certificates (JSON)

A `stimulus-current` certificate claims that a stimulator able to give at most a current `I_max`
reaches the threshold of a nerve or muscle with pulses of width `t`, and with every longer pulse
(`Englib.Biomedical.StrengthDuration`, Lapicque): the threshold current is `I_rh (1 + c / t)`. This
is not medical advice.

```json
{ "kind": "stimulus-current", "rheobase": {...}, "chronaxie": {...}, "width": {...}, "maxCurrent":
  {...} }
```

Units: one current unit (mA) for the rheobase and the limit; one time unit (ms) for the chronaxie
and the width.

## Main definitions

* `Cert.StimulusLit`, `Cert.VerifiedStimulus`, `Cert.verifyStimulusJson`.

## Main statements

* `Cert.VerifiedStimulus.current_le`: **the threshold is reached within the limit**, with this
  pulse width and every longer one.

## Tags

certificate, JSON, strength-duration, chronaxie, rheobase, stimulation
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure StimulusLit where
  /-- Must be `"stimulus-current"`. -/
  kind : String
  /-- Rheobase: threshold for very long pulses. -/
  rheobase : RatLit
  /-- Chronaxie: width at twice the rheobase. -/
  chronaxie : RatLit
  /-- Pulse width. -/
  width : RatLit
  /-- Largest current of the stimulator. -/
  maxCurrent : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the threshold current at most the limit. -/
def StimulusCheck (Irh chron t Imax : ℚ) : Prop :=
  0 ≤ Irh ∧ 0 ≤ chron ∧ 0 < t ∧ StrengthDuration.current Irh chron t ≤ Imax

instance (Irh chron t Imax : ℚ) : Decidable (StimulusCheck Irh chron t Imax) := by
  unfold StimulusCheck; infer_instance

/-- A verified `stimulus-current` certificate. -/
structure VerifiedStimulus where
  /-- Rheobase: threshold for very long pulses. -/
  Irh : ℚ
  /-- Chronaxie: width at twice the rheobase. -/
  chron : ℚ
  /-- Pulse width. -/
  t : ℚ
  /-- Largest current of the stimulator. -/
  Imax : ℚ
  /-- **Proof** of the check. -/
  ok : StimulusCheck Irh chron t Imax

/-- **The threshold is reached within the limit**, with this pulse width and every longer one. -/
theorem VerifiedStimulus.current_le (V : VerifiedStimulus) {t' : ℚ} (h : V.t ≤ t') :
    StrengthDuration.current V.Irh V.chron t' ≤ V.Imax :=
  (StrengthDuration.current_anti V.ok.1 V.ok.2.1 V.ok.2.2.1 h).trans V.ok.2.2.2

/-- Validate a raw `stimulus-current` certificate. -/
def verifyStimulus (c : StimulusLit) : Except String VerifiedStimulus := do
  unless c.kind = "stimulus-current" do
    throw s!"kind: expected \"stimulus-current\", got \"{c.kind}\""
  checkVector "data" #[c.rheobase, c.chronaxie, c.width, c.maxCurrent] 4
  let Irh := c.rheobase.toRat
  let chron := c.chronaxie.toRat
  let t := c.width.toRat
  let Imax := c.maxCurrent.toRat
  if h : StimulusCheck Irh chron t Imax then
    pure ⟨Irh, chron, t, Imax, h⟩
  else
    unless decide (0 ≤ Irh ∧ 0 ≤ chron) do throw "rheobase, chronaxie: must not be negative"
    unless decide (0 < t) do throw "width: must be positive"
    let got := StrengthDuration.current Irh chron t
    let need := if Irh < Imax then
      s!" A width of {showShort (Irh * chron / (Imax - Irh))} reaches it" else
      " No width reaches it: the limit is not above the rheobase"
    throw s!"current: the threshold is {showShort got}, above the limit of {showShort Imax}.{need}"

/-- Parse a JSON string and `verifyStimulus` it. -/
def verifyStimulusJson (s : String) : Except String VerifiedStimulus := do
  let j ← Json.parse s
  let c ← fromJson? (α := StimulusLit) j
  verifyStimulus c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalStimulus

open Englib.Run Englib.Cert

/-- Checks `stimulus-current` certificates. -/
def checkStimulus : KindCheck := .simple fun contents => do
  let V ← verifyStimulusJson contents
  pure ("threshold-reached",
    s!"  (threshold {showShort (StrengthDuration.current V.Irh V.chron V.t)}; ",
    ["Lapicque's strength-duration curve fitted to this nerve or muscle",
      "not medical advice: the safety limits on charge and current density are other checks"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "stimulus-current", check := checkStimulus }]

end Englib.Cert.Kinds.BiomedicalStimulus
