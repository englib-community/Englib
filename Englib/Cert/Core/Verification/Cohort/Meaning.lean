/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Verification.Cohort
public import Englib.Core.Verification.Cohort

/-!
# Mesh studies over a cohort: what a verified certificate means

What a verified `cohort-convergence` certificate proves (`Englib.Cert.Core.Verification.Cohort`
runs the check without Mathlib).

## Main statements

* `Cert.VerifiedCohort.error_le`: **the error of every case on the chosen mesh is at most
  `maxError`**.
* `Cert.VerifiedCohort.sample_le`: for absolute errors, every sample of every case is within
  `maxError` of its reference.
* `Cert.VerifiedCohort.cov_le`: **the coefficient of variation of the errors is at most
  `maxCov`**, when given.
-/

@[expose] public section

namespace Englib.Cert

open Englib.Verification.Cohort

/-- **The error of every case on the chosen mesh is at most `maxError`.** -/
theorem VerifiedCohort.error_le (V : VerifiedCohort) {p : List ℚ × List ℚ} (hp : p ∈ V.data) :
    caseError V.rel p.1 p.2 ≤ V.m :=
  (V.ok.2.1 p hp).caseError_le

/-- For absolute errors, **every sample of every case is within `maxError` of its
reference**. -/
theorem VerifiedCohort.sample_le (V : VerifiedCohort) (h : V.rel = false)
    {p : List ℚ × List ℚ} (hp : p ∈ V.data) {d : ℚ} (hd : d ∈ diffs p.1 p.2) : |d| ≤ V.m := by
  have hok := V.ok.2.1 p hp
  rw [h] at hok
  exact hok.abs_le hd

/-- **The coefficient of variation of the errors is at most `maxCov`**, when given. -/
theorem VerifiedCohort.cov_le (V : VerifiedCohort) {c : ℚ} (h : V.c? = some c) :
    cov (V.data.map fun p => caseError V.rel p.1 p.2) ≤ c := by
  have hok := V.ok.2.2
  rw [h] at hok
  exact Verification.Cohort.cov_le hok

end Englib.Cert
