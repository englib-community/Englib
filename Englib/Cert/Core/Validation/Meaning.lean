/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Validation
public import Englib.Core.Elementary.RatAbs
public import Englib.Core.Validation.AreaMetric
public import Englib.Core.Validation.Comparison
public import Englib.Core.Validation.Paired

/-!
# Validation metric certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedAreaMetric.eq`.
* `Cert.VerifiedAreaMetric.le`.
* `Cert.VerifiedValidationComparison.bound`.
* `Cert.VerifiedValidationComparison.model_error_le`.
* `Cert.VerifiedPairedComparison.rms_le`.
* `Cert.VerifiedPairedComparison.le_pearson`.
-/

@[expose] public section

open Englib.Run Englib.Cert Englib.AreaMetric

namespace Englib.Cert

/-- **The exact value of the area metric** (Eq. (12.52)). -/
theorem VerifiedAreaMetric.eq (V : VerifiedAreaMetric) :
    areaMetric V.lo V.hi V.ys = areaSum V.lo V.hi V.ys V.b V.rest :=
  areaMetric_eq V.ok.1 V.ok.2.1 V.ok.2.2.1 V.ok.2.2.2.1

/-- **The area metric is at most `maxArea`.** -/
theorem VerifiedAreaMetric.le (V : VerifiedAreaMetric) : areaMetric V.lo V.hi V.ys ≤ V.m := by
  rw [V.eq]
  exact_mod_cast (areaSumQ_eq V.lo V.hi V.ys V.b V.rest ▸ V.ok.2.2.2.2)

open Englib.Comparison in
/-- **`U_val + |E| ≤ maxModelError`**, for the real validation uncertainty of Roache 2017,
Eq. (3) or (4). -/
theorem VerifiedValidationComparison.bound (V : VerifiedValidationComparison) :
    uVal V.agg V.un V.ui V.ud + |((V.S - V.D : ℚ) : ℝ)| ≤ V.m := by
  have h := (uVal_le_iff V.agg V.un V.ui V.ud (V.m - |V.S - V.D|)).2
    (by simpa only [Rat.abs_eq_abs] using V.ok.2.2.2)
  push_cast at h ⊢
  linarith

open Englib.Comparison in
/-- **Any model error in the interval `E ± U_val` (Roache 2017, Eq. (5b)) is at most
`maxModelError` in absolute value.** -/
theorem VerifiedValidationComparison.model_error_le (V : VerifiedValidationComparison) {δ : ℝ}
    (h₁ : ((V.S - V.D : ℚ) : ℝ) - uVal V.agg V.un V.ui V.ud ≤ δ)
    (h₂ : δ ≤ ((V.S - V.D : ℚ) : ℝ) + uVal V.agg V.un V.ui V.ud) : |δ| ≤ V.m :=
  (abs_le_of_mem h₁ h₂).trans V.bound

open Englib.Paired in
/-- **The RMS error is at most `maxRms`**, when the certificate gives it. -/
theorem VerifiedPairedComparison.rms_le (V : VerifiedPairedComparison) {b : ℚ}
    (h : V.b? = some b) : rms V.xs ≤ b := by
  have hok := V.ok.2.2.1
  rw [h] at hok
  exact Paired.rms_le hok

open Englib.Paired in
/-- **Pearson's coefficient is at least `minCorrelation`**, when the certificate gives it. -/
theorem VerifiedPairedComparison.le_pearson (V : VerifiedPairedComparison) {r : ℚ}
    (h : V.r? = some r) : (r : ℝ) ≤ pearson V.xs := by
  have hok := V.ok.2.2.2
  rw [h] at hok
  exact Paired.le_pearson hok.1

end Englib.Cert
