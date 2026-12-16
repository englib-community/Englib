/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Finance.CapitalRatio
public import Englib.Finance.CapitalRatio

/-!
# Capital ratio certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCapitalRatio.ratio_ge`.
* `Cert.VerifiedCapitalRatio.rwa_le_of_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The ratio is at least the minimum.** -/
theorem VerifiedCapitalRatio.ratio_ge (V : VerifiedCapitalRatio) :
    V.k ≤ CapitalRatio.ratio V.C V.w V.a := by
  have h_V_ok := V.ok
  simp only [CapitalRatioCheck, Englib.CapitalRatio.rwaQ_eq] at h_V_ok
  obtain ⟨-, hR, hk, h⟩ := h_V_ok
  rw [CapitalRatio.ok_iff hk hR, le_div_iff₀ hk, mul_comm]
  exact h

end Englib.Cert

namespace Englib.Cert


/-- **With these weights or any lower ones**, the risk-weighted assets stay at most `C / k`. -/
theorem VerifiedCapitalRatio.rwa_le_of_le (V : VerifiedCapitalRatio) {w' : Fin V.n → ℚ}
    (h : ∀ i, w' i ≤ V.w i) : CapitalRatio.rwa w' V.a ≤ V.C / V.k := by
  have h_V_ok := V.ok
  simp only [CapitalRatioCheck, Englib.CapitalRatio.rwaQ_eq] at h_V_ok
  obtain ⟨ha, -, hk, hC⟩ := h_V_ok
  rw [le_div_iff₀ hk, mul_comm]
  exact (mul_le_mul_of_nonneg_left (CapitalRatio.rwa_mono ha h) hk.le).trans hC

end Englib.Cert
