/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.Dosing
public import Englib.Biomedical.Dosing

/-!
# Dosing certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDosing.peak_le`.
* `Cert.VerifiedDosing.trough_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **No peak is above the limit.** -/
theorem VerifiedDosing.peak_le (V : VerifiedDosing) {r : ℝ} (hl : (V.data.keepLow : ℝ) ≤ r)
    (hr : r ≤ V.data.keepHigh) (n : ℕ) : Dosing.peak (V.data.dose : ℝ) r n ≤ V.data.high := by
  have h_V_ok := V.ok
  simp only [Englib.Dosing.Plan.CheckQ_eq] at h_V_ok
  exact Dosing.Plan.peak_le h_V_ok hl hr n

end Englib.Cert

namespace Englib.Cert


/-- **Enough is left** before every later dose. -/
theorem VerifiedDosing.trough_ge (V : VerifiedDosing) {r : ℝ} (hl : (V.data.keepLow : ℝ) ≤ r)
    {n : ℕ} (hn : V.data.after ≤ n) :
    (V.data.low : ℝ) ≤ r * Dosing.peak (V.data.dose : ℝ) r n := by
  have h_V_ok := V.ok
  simp only [Englib.Dosing.Plan.CheckQ_eq] at h_V_ok
  exact Dosing.Plan.trough_ge h_V_ok hl hn

end Englib.Cert
