/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Environmental.HazardQuotient
public import Englib.Environmental.HazardQuotient
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Hazard index certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedHazard.index_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- `hazardIndex` is the sum of the model's hazard quotients. -/
theorem hazardIndex_eq {n : ℕ} (C R : Fin n → ℚ) (IR EF ED BW AT : ℚ) :
    hazardIndex C R IR EF ED BW AT =
      ∑ i, HazardQuotient.hazard (HazardQuotient.dose (C i) IR EF ED BW AT) (R i) := by
  simp only [hazardIndex, HazardQuotient.hazardQ_eq, HazardQuotient.doseQ_eq, Fin.sum_ofFn]

/-- **The hazard index is at most 1**, also for any lower concentrations. -/
theorem VerifiedHazard.index_le (V : VerifiedHazard) {C : Fin V.n → ℚ} (h : ∀ i, C i ≤ V.C i) :
    hazardIndex C V.R V.IR V.EF V.ED V.BW V.AT ≤ 1 := by
  obtain ⟨hB, hI, hR, hH⟩ := V.ok
  rw [hazardIndex_eq] at hH ⊢
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hH
  unfold HazardQuotient.hazard HazardQuotient.dose
  apply div_le_div_of_nonneg_right _ (hR i).le
  apply div_le_div_of_nonneg_right _ hB.le
  have := mul_le_mul_of_nonneg_right (h i) hI
  nlinarith

end Englib.Cert
