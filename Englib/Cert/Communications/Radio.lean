/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Communications.Radio
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Radio link certificates (JSON)

A `radio-link` certificate claims that a free-space radio link delivers at least the receiver's
sensitivity times a margin, at a given distance and every shorter one
(`Englib.Communications.Radio`, Friis): the power received is `P Gt Gr (λ / 4π)² / d²`:

```json
{ "kind": "radio-link", "power": {...}, "gainTx": {...}, "gainRx": {...},
  "wavelength": {...}, "distance": {...}, "sensitivity": {...}, "margin": {...} }
```

Units: W, no unit (linear gains, not dB), no unit, m, m, W, no unit (linear, at least 1; a fade
margin of 10 dB is 10).

## Main definitions

* `Cert.RadioLit`, `Cert.VerifiedRadio`, `Cert.verifyRadioJson`.

## Main statements

* `Cert.VerifiedRadio.received_ge`: **the power received is at least the sensitivity times the
  margin**, at every distance up to the one given.

## Tags

certificate, JSON, radio link, Friis, link budget
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RadioLit where
  /-- Must be `"radio-link"`. -/
  kind : String
  /-- Power sent (W). -/
  power : RatLit
  /-- Gain of the transmitting antenna (linear). -/
  gainTx : RatLit
  /-- Gain of the receiving antenna (linear). -/
  gainRx : RatLit
  /-- Wavelength (m). -/
  wavelength : RatLit
  /-- Distance (m). -/
  distance : RatLit
  /-- Sensitivity of the receiver (W). -/
  sensitivity : RatLit
  /-- Margin (linear, at least 1). -/
  margin : RatLit
  deriving FromJson, ToJson, Repr

/-- An upper bound of `π` (Mathlib's `Real.pi_lt_d6`). -/
def radioPiHi : ℚ := 3141593 / 1000000

/-- A lower bound of the Friis constant, with `π ≤ radioPiHi`. -/
def friisLo (P Gt Gr w : ℚ) : ℚ := P * Gt * Gr * w ^ 2 / (16 * radioPiHi ^ 2)

/-- The check: physical data, a margin of at least 1, and the power received at the distance at
least the sensitivity times the margin. -/
def RadioCheck (P Gt Gr w d s m : ℚ) : Prop :=
  0 ≤ P ∧ 0 ≤ Gt ∧ 0 ≤ Gr ∧ 0 < d ∧ 1 ≤ m ∧ m * s * d ^ 2 ≤ friisLo P Gt Gr w

instance (P Gt Gr w d s m : ℚ) : Decidable (RadioCheck P Gt Gr w d s m) := by
  unfold RadioCheck; infer_instance

/-- A verified `radio-link` certificate. -/
structure VerifiedRadio where
  /-- Power (W). -/
  P : ℚ
  /-- Transmit gain. -/
  Gt : ℚ
  /-- Receive gain. -/
  Gr : ℚ
  /-- Wavelength (m). -/
  w : ℚ
  /-- Distance (m). -/
  d : ℚ
  /-- Sensitivity (W). -/
  s : ℚ
  /-- Margin. -/
  m : ℚ
  /-- **Proof** of the check. -/
  ok : RadioCheck P Gt Gr w d s m

lemma friisLo_le (P Gt Gr w : ℚ) (hP : 0 ≤ P) (ht : 0 ≤ Gt) (hr : 0 ≤ Gr) :
    (friisLo P Gt Gr w : ℝ) ≤ Radio.friis P Gt Gr w := by
  have hpi : Real.pi ≤ (radioPiHi : ℝ) := by
    have := Real.pi_lt_d6
    simp only [radioPiHi]; push_cast; linarith
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have k : (0 : ℝ) ≤ (P : ℝ) * Gt * Gr * w ^ 2 := by
    have : (0 : ℚ) ≤ P * Gt * Gr * w ^ 2 := by positivity
    exact_mod_cast this
  simp only [friisLo, Radio.friis]
  push_cast
  rw [div_pow, mul_pow, show (P : ℝ) * Gt * Gr * (w ^ 2 / (4 ^ 2 * Real.pi ^ 2)) =
    P * Gt * Gr * w ^ 2 / (16 * Real.pi ^ 2) by ring]
  exact div_le_div_of_nonneg_left k (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpi0.le hpi 2) (by norm_num))

/-- **The power received is at least the sensitivity times the margin**, at every distance
`0 < e ≤ d`. -/
theorem VerifiedRadio.received_ge (V : VerifiedRadio) {e : ℝ} (he : 0 < e) (hed : e ≤ V.d) :
    (V.m : ℝ) * V.s ≤ Radio.received (Radio.friis V.P V.Gt V.Gr V.w) e := by
  obtain ⟨hP, ht, hr, hd, -, h⟩ := V.ok
  have f := friisLo_le V.P V.Gt V.Gr V.w hP ht hr
  have h' : ((V.m * V.s * V.d ^ 2 : ℚ) : ℝ) ≤ (friisLo V.P V.Gt V.Gr V.w : ℚ) := by
    exact_mod_cast h
  push_cast at h'
  have hg : (V.m : ℝ) * V.s * V.d ^ 2 ≤ Radio.friis V.P V.Gt V.Gr V.w := h'.trans f
  unfold Radio.received
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt 0 ((V.m : ℝ) * V.s) with hms | hms
  · calc (V.m : ℝ) * V.s * e ^ 2 ≤ V.m * V.s * V.d ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hed 2) hms
      _ ≤ _ := hg
  · have : (V.m : ℝ) * V.s * e ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hms.le (sq_nonneg e)
    have : (0 : ℝ) ≤ Radio.friis V.P V.Gt V.Gr V.w := le_trans (by
      have : (0 : ℚ) ≤ friisLo V.P V.Gt V.Gr V.w := by unfold friisLo; positivity
      exact_mod_cast this) f
    linarith

/-- Validate a raw `radio-link` certificate. -/
def verifyRadio (c : RadioLit) : Except String VerifiedRadio := do
  unless c.kind = "radio-link" do throw s!"kind: expected \"radio-link\", got \"{c.kind}\""
  checkVector "data" #[c.power, c.gainTx, c.gainRx, c.wavelength, c.distance, c.sensitivity,
    c.margin] 7
  let P := c.power.toRat
  let Gt := c.gainTx.toRat
  let Gr := c.gainRx.toRat
  let w := c.wavelength.toRat
  let d := c.distance.toRat
  let s := c.sensitivity.toRat
  let m := c.margin.toRat
  if h : RadioCheck P Gt Gr w d s m then
    pure ⟨P, Gt, Gr, w, d, s, m, h⟩
  else
    unless decide (0 ≤ P ∧ 0 ≤ Gt ∧ 0 ≤ Gr) do throw "power, gainTx, gainRx: must not be negative"
    unless decide (0 < d) do throw "distance: must be positive"
    unless decide (1 ≤ m) do throw "margin: must be at least 1 (linear)"
    let got := friisLo P Gt Gr w / d ^ 2
    throw s!"link: at {showShort (d / 1000)} km about {showShort got} W arrives, less than the \
      sensitivity times the margin, {showShort (m * s)} W{beyondText got (m * s)}. Twice the \
      distance costs four times the power: more gain, more power or a shorter hop (a relay) \
      closes it"

/-- Parse a JSON string and `verifyRadio` it. -/
def verifyRadioJson (s : String) : Except String VerifiedRadio := do
  let j ← Json.parse s
  let c ← fromJson? (α := RadioLit) j
  verifyRadio c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CommunicationsRadio

open Englib.Run Englib.Cert

/-- Checks `radio-link` certificates. -/
def checkRadio : KindCheck := .simple fun contents => do
  let V ← verifyRadioJson contents
  pure ("link-closes",
    s!"  (at least {showShort (friisLo V.P V.Gt V.Gr V.w / V.d ^ 2)} W at " ++
      s!"{showShort (V.d / 1000)} km, {showShort (V.m * V.s)} W needed; ",
    ["free space, far from the antennas: no ground, walls, rain or obstacles",
      "the antennas aligned; cable and connector losses included in the gains"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "radio-link", check := checkRadio }]

end Englib.Cert.Kinds.CommunicationsRadio
