/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Verification.Cohort.Defs
public import Englib.Core.Elementary.RatAbs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Order

/-!
# Mesh studies over a cohort: the discretization error of every case

A mesh resolution study done on one case (one patient, one geometry) says little about the
next: Galappaththige et al., "Credibility assessment of patient-specific computational modeling
using patient-specific cardiac modeling as an exemplar", *PLOS Comput. Biol.* 18 (2022)
e1010541, Section 3.1, ran four meshes for each of 24 patient-specific ventricular models and
found that the discretization error on the medium mesh varied widely across patients, with one
outlier: "a single-patient mesh resolution study could lead to an erroneous conclusion
regarding appropriate step-sizes for other patients". They measured the error of each patient
against the finest mesh, for a scalar (a normalised activation time) and for a signal (the ECG,
by the scaled infinity norm `‖φ_X − φ_H‖∞ / ‖φ_H‖∞`), and summarised the cohort by the
coefficient of variation of the errors (their Table 4).

This module states those errors and decides, with fractions, that the error of a case is at
most a bound, and that the coefficient of variation of the errors over a cohort is at most a
bound.

## Main definitions

* `Cohort.caseError`, `Cohort.ErrLe` (in `Cohort.Defs`): the error of a case, absolute or
  relative, and its decidable bound.
* `Cohort.cov`: the coefficient of variation, sample standard deviation over mean.

## Main statements

* `Cohort.le_maxAbs`: every sample is at most the infinity norm in absolute value.
* `Cohort.ErrLe.abs_le`, `Cohort.ErrLe.abs_le_rel`: **every sample of the difference with the
  reference is within the bound** (absolute), or within the bound times `‖r‖∞` (relative).
* `Cohort.ErrLe.caseError_le`: **the error of the case is at most the bound**.
* `Cohort.cov_le`: **`CovLe es c` implies that the coefficient of variation is at most `c`**.

## Implementation notes

The reference is the finest mesh, as in Galappaththige et al. (2022): the errors are differences
with it, not with the exact solution. Signals are compared sample by sample, on the same
samples; Galappaththige et al. also estimated a time lag between ECGs, which is not done here.
The coefficient of variation uses the sample standard deviation (divisor `n − 1`); the paper
does not say which divisor its Table 4 uses.

## Tags

solution verification, mesh convergence, cohort, patient-specific model, coefficient of
variation, infinity norm

## Summary

- Contents: mesh studies repeated over a cohort of cases (Galappaththige et al. 2022): the
  error of each case against its finest mesh, absolute or by the scaled infinity norm, and the
  coefficient of variation of the errors
- Results: **every sample of every case within the bound; the coefficient of variation decided
  exactly, the square root squared out**
-/

@[expose] public section

namespace Englib

namespace Verification

namespace Cohort

/-- The fold of `maxAbs` never goes below its start. -/
theorem le_foldl_max (l : List ℚ) (m : ℚ) : m ≤ l.foldl (fun m x => max m |x|) m := by
  induction l generalizing m with
  | nil => exact le_rfl
  | cons y l ih => exact (le_max_left m |y|).trans (ih _)

/-- Every element of the list is at most the fold in absolute value. -/
theorem abs_le_foldl_max {l : List ℚ} {x : ℚ} (hx : x ∈ l) (m : ℚ) :
    |x| ≤ l.foldl (fun m x => max m |x|) m := by
  induction l generalizing m with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.1 hx with rfl | h
    · exact (le_max_right m |x|).trans (le_foldl_max l _)
    · exact ih h _

/-- **Every sample is at most the infinity norm** in absolute value. -/
theorem le_maxAbs {l : List ℚ} {x : ℚ} (hx : x ∈ l) : |x| ≤ maxAbs l := by
  have h := abs_le_foldl_max hx 0
  simpa only [maxAbs, Rat.abs_eq_abs] using h

/-- The infinity norm is nonnegative. -/
theorem maxAbs_nonneg (l : List ℚ) : 0 ≤ maxAbs l := by
  have h := le_foldl_max l 0
  simpa only [maxAbs, Rat.abs_eq_abs] using h

/-- **Absolute error: every sample of the difference is within the bound.** -/
theorem ErrLe.abs_le {v r : List ℚ} {m : ℚ} (h : ErrLe false v r m) {d : ℚ}
    (hd : d ∈ diffs v r) : |d| ≤ m := by
  have h2 := h.2
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  exact (le_maxAbs hd).trans h2

/-- **Relative error: every sample of the difference is within the bound times `‖r‖∞`.** -/
theorem ErrLe.abs_le_rel {v r : List ℚ} {m : ℚ} (h : ErrLe true v r m) {d : ℚ}
    (hd : d ∈ diffs v r) : |d| ≤ m * maxAbs r :=
  (le_maxAbs hd).trans (by simpa only [↓reduceIte] using h.2.2)

/-- **The error of the case is at most the bound**, absolute or relative. -/
theorem ErrLe.caseError_le {rel : Bool} {v r : List ℚ} {m : ℚ} (h : ErrLe rel v r m) :
    caseError rel v r ≤ m := by
  cases rel with
  | false => simpa only [caseError, ErrLe, Bool.false_eq_true, ↓reduceIte] using h.2
  | true =>
    obtain ⟨hpos, hle⟩ := by simpa only [ErrLe, ↓reduceIte] using h.2
    simp only [caseError, ↓reduceIte]
    rw [div_le_iff₀ hpos]
    exact hle

/-- The coefficient of variation of a list: the sample standard deviation
`√(Σ (e − ē)² / (n − 1))` over the mean `ē`. Not meaningful for fewer than two values or a
nonpositive mean. -/
noncomputable def cov (es : List ℚ) : ℝ :=
  Real.sqrt ((sumSqDev es : ℝ) / ((es.length : ℝ) - 1)) / (mean es : ℝ)

/-- **The coefficient of variation is at most `c`** when `CovLe es c` holds. -/
theorem cov_le {es : List ℚ} {c : ℚ} (h : CovLe es c) : cov es ≤ c := by
  obtain ⟨hc, hn, hm, hs⟩ := h
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hm' : (0 : ℝ) < mean es := by exact_mod_cast hm
  have hn' : (1 : ℝ) < es.length := by exact_mod_cast hn
  have hs' : (sumSqDev es : ℝ) ≤ ((es.length : ℝ) - 1) * (c : ℝ) ^ 2 * (mean es : ℝ) ^ 2 := by
    exact_mod_cast hs
  unfold cov
  rw [div_le_iff₀ hm', Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Cohort

end Verification

end Englib
