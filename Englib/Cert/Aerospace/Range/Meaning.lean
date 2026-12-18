/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Aerospace.Range
public import Englib.Aerospace.Range
public import Englib.Core.Elementary.Log

/-!
# Aircraft range certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRange.range_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The aircraft flies at least the distance claimed** (Breguet range, constant speed, `L/D`
and fuel consumption). -/
theorem VerifiedRange.range_le (R : VerifiedRange) :
    (R.minRange : ℝ) ≤ Range.distance R.V R.c R.LD R.W₀ R.W₁ := by
  obtain ⟨hV, hc, hLD, -, -, hok, hm⟩ := R.ok
  rw [LogBounds.OkQ_eq, LogBounds.chooseQ_eq] at hok
  have hl := (LogBounds.mem hok rangeTerms).1
  have k : (0 : ℝ) ≤ (R.V : ℝ) / R.c * R.LD := by
    have : (0 : ℚ) ≤ R.V / R.c * R.LD := by positivity
    exact_mod_cast this
  have hm' : (R.minRange : ℝ) ≤ (rangeLo R.V R.c R.LD R.W₀ R.W₁ : ℚ) := by exact_mod_cast hm
  simp only [rangeLo, LogBounds.loQ_eq, LogBounds.chooseQ_eq] at hm'
  unfold Range.distance
  push_cast [rangeRatio] at hm' hl ⊢
  exact hm'.trans (mul_le_mul_of_nonneg_left hl k)

end Englib.Cert
