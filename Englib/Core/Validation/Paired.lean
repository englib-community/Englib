/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Validation.Paired.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Order

/-!
# Paired comparison of a simulation with measurements: RMS error and correlation

A simulation is compared with measurements of the same quantity at the same sites: activation
times or action potential durations at the recording sites of an optical or electrode map, for
example. Each site gives a pair `(s, m)`, simulated and measured. Pathmanathan and Gray,
"Validation and Trustworthiness of Multiscale Models of Cardiac Electrophysiology", *Front.
Physiol.* 9 (2018) 106, Figure 4, show such comparisons: error maps of depolarisation time and
APD against optical mapping (A), and extracellular potentials at the 528 electrodes of a plaque
compared with the root mean squared (RMS) error and Pearson's correlation coefficient (B), the
two metrics here. The RMS error measures the difference in the units of the
quantity; the correlation measures how well the pattern (the shape of the map) is reproduced,
whatever a uniform shift or scale.

With `n` pairs:
* the RMS error is `√(Σ (s − m)² / n)`;
* Pearson's coefficient is `(n Σ s m − Σ s Σ m) / √((n Σ s² − (Σ s)²)(n Σ m² − (Σ m)²))`, the
  usual computational form of the sample correlation;
* the bias is `Σ (s − m) / n`.

## Main definitions

* `Paired.rms`, `Paired.pearson`: the two metrics, real numbers.
* `Paired.RmsLe`, `Paired.CorrGe` (in `Paired.Defs`): their decidable forms, with fractions.

## Main statements

* `Paired.rms_le`: **`RmsLe xs b` implies that the RMS error is at most `b`.**
* `Paired.le_pearson`: **`CorrGe xs r` implies that Pearson's coefficient is at least `r`.**

## Implementation notes

The square roots are squared out, so the checker decides both claims exactly. The metrics say
nothing about the uncertainty of the measurements, nor about the registration of simulated and
measured sites, nor about what threshold is enough for a use of the model: Pathmanathan and
Gray (2018) give no threshold, and the user states one. Several validation metrics exist
(Oberkampf and Roy 2010, Chapter 12); these two are the ones of that figure, panel (B).

## Tags

validation, validation metric, RMS error, correlation, activation map, cardiac electrophysiology

## Summary

- Contents: paired comparison of simulated and measured values at the same sites (RMS error,
  Pearson's correlation, bias), as in Pathmanathan and Gray 2018
- Results: **exact decision of `RMS ≤ b` and `r ≥ r_min`, the square roots squared out**
-/

@[expose] public section

namespace Englib

namespace Paired

/-- The root mean squared difference `√(Σ (s − m)² / n)` (`0` for no pairs), in the units of
the quantity. -/
noncomputable def rms (xs : List (Rat × Rat)) : ℝ :=
  Real.sqrt ((sse xs : ℝ) / xs.length)

/-- Pearson's correlation coefficient of the simulated and measured values, in its computational
form `(n Σ s m − Σ s Σ m) / √((n Σ s² − (Σ s)²)(n Σ m² − (Σ m)²))`. Not meaningful when one
series is constant (the denominator is `0`, and the value `0`). -/
noncomputable def pearson (xs : List (Rat × Rat)) : ℝ :=
  (covN xs : ℝ) / Real.sqrt ((varSimN xs : ℝ) * varMeasN xs)

/-- **The RMS error is at most `b`** when `RmsLe xs b` holds. -/
theorem rms_le {xs : List (Rat × Rat)} {b : Rat} (h : RmsLe xs b) : rms xs ≤ b := by
  obtain ⟨hb, hs⟩ := h
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  unfold rms
  rw [Real.sqrt_le_iff]
  refine ⟨hb', ?_⟩
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · have hn : (0 : ℝ) < xs.length := by exact_mod_cast hpos
    rw [div_le_iff₀ hn]
    have : ((sse xs : ℚ) : ℝ) ≤ (xs.length : ℝ) * (b : ℝ) ^ 2 := by exact_mod_cast hs
    linarith

/-- **Pearson's coefficient is at least `r`** when `CorrGe xs r` holds. -/
theorem le_pearson {xs : List (Rat × Rat)} {r : Rat} (h : CorrGe xs r) :
    (r : ℝ) ≤ pearson xs := by
  obtain ⟨hr, hs, hm, hc, hsq⟩ := h
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hc' : (0 : ℝ) ≤ covN xs := by exact_mod_cast hc
  have hv : (0 : ℝ) < (varSimN xs : ℝ) * varMeasN xs := by
    apply mul_pos <;> exact_mod_cast ‹_›
  have hsq' : (r : ℝ) ^ 2 * ((varSimN xs : ℝ) * varMeasN xs) ≤ (covN xs : ℝ) ^ 2 := by
    exact_mod_cast hsq
  unfold pearson
  rw [le_div_iff₀ (Real.sqrt_pos.2 hv)]
  calc (r : ℝ) * Real.sqrt ((varSimN xs : ℝ) * varMeasN xs)
      = Real.sqrt ((r : ℝ) ^ 2 * ((varSimN xs : ℝ) * varMeasN xs)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr']
    _ ≤ Real.sqrt ((covN xs : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq'
    _ = covN xs := Real.sqrt_sq hc'

end Paired

end Englib
