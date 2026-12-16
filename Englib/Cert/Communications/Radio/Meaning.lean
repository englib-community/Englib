/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Communications.Radio
public import Englib.Communications.Radio
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Radio link certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.friisLo_le`.
* `Cert.VerifiedRadio.received_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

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

end Englib.Cert

namespace Englib.Cert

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

end Englib.Cert
