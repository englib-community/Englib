/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Signal.Requirement
public import Englib.Core.Signal.Temporal

/-!
# Signal requirements: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSignalRequirement.holds_samples`, `.fails_samples`: about the samples.
* `Cert.VerifiedSignalRequirement.holds_between`, `.fails_between`: about every signal through the
  samples within the rate limits.
-/

@[expose] public section

open Englib.Run Englib.Cert Englib.Temporal

namespace Englib.Cert

variable (W : VerifiedSignalRequirement)

/-- The first sample lies in the first cell of both readings. -/
private lemma first_claim {c : Cells} {a : Row} {P : ℝ → Prop} (h : c.Claims a P)
    (h0 : a.get 0 = true) (hl : c.l 0 = W.record.t 0) (hr : c.l 0 ≤ c.r 0) :
    P (W.record.t 0) := by
  have := (h 0 h0).2 (c.l 0) le_rfl (by exact_mod_cast hr)
  rwa [hl] at this

/-- By samples: a requirement shown to hold does hold, at the first sample time, for the values
`x` takes at the sample times. -/
theorem VerifiedSignalRequirement.holds_samples (hr : W.rate = none) (hh : W.holds = true)
    {x : ℝ → ℕ → ℝ}
    (hx : ∀ i j, j < W.record.times.size → x (W.record.t j) i = W.record.v i j) :
    Temporal.holds W.record.sampleTimes (W.record.t 0) (W.record.bySamples).stop
      x W.margin W.formula
      (W.record.t 0) := by
  have h0 := W.answer
  simp only [hr, hh, ↓reduceIte] at h0
  have hf := Record.fits_samples W.increasing hx
  exact first_claim W (Cells.sound hf W.formula W.forward).1 h0 rfl le_rfl

/-- By samples: a requirement shown to be violated is violated. -/
theorem VerifiedSignalRequirement.fails_samples (hr : W.rate = none) (hh : W.holds = false)
    {x : ℝ → ℕ → ℝ}
    (hx : ∀ i j, j < W.record.times.size → x (W.record.t j) i = W.record.v i j) :
    Temporal.fails W.record.sampleTimes (W.record.t 0) (W.record.bySamples).stop
      x W.margin W.formula
      (W.record.t 0) := by
  have h0 := W.answer
  simp only [hr, hh, Bool.false_eq_true, ↓reduceIte] at h0
  have hf := Record.fits_samples W.increasing hx
  exact first_claim W (Cells.sound hf W.formula W.forward).2 h0 rfl le_rfl

/-- Between samples: a requirement shown to hold does hold for every signal through the samples
that changes no faster than the rate limits. -/
theorem VerifiedSignalRequirement.holds_between {rate : Array ℚ} (hr : W.rate = some rate)
    (hh : W.holds = true) {x : ℝ → ℕ → ℝ} (hx : W.record.Admits rate x) :
    Temporal.holds W.record.duration (W.record.t 0) (W.record.between rate).stop
      x W.margin W.formula
      (W.record.t 0) := by
  have h0 := W.answer
  simp only [hr, hh, ↓reduceIte] at h0
  have hf := Record.fits_between W.increasing W.some_sample hx
  exact first_claim W (Cells.sound hf W.formula W.forward).1 h0 rfl le_rfl

/-- Between samples: a requirement shown to be violated is violated by every such signal. -/
theorem VerifiedSignalRequirement.fails_between {rate : Array ℚ} (hr : W.rate = some rate)
    (hh : W.holds = false) {x : ℝ → ℕ → ℝ} (hx : W.record.Admits rate x) :
    Temporal.fails W.record.duration (W.record.t 0) (W.record.between rate).stop
      x W.margin W.formula
      (W.record.t 0) := by
  have h0 := W.answer
  simp only [hr, hh, Bool.false_eq_true, ↓reduceIte] at h0
  have hf := Record.fits_between W.increasing W.some_sample hx
  exact first_claim W (Cells.sound hf W.formula W.forward).2 h0 rfl le_rfl

end Englib.Cert
