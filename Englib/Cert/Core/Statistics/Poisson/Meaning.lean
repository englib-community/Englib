/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Statistics.Poisson
public import Englib.Core.Statistics.Poisson

/-!
# Failure rate bound certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFailureRateBound.rejects`.
-/

@[expose] public section

open ProbabilityTheory MeasureTheory
open scoped NNReal

namespace Englib.Cert.VerifiedFailureRateBound

variable (V : VerifiedFailureRateBound)

/-- **The observation rejects every failure rate from `λᵤ` on**: for every rate `λ ≥ λᵤ`, at
most `k` failures in the exposure `T` (Mathlib's Poisson distribution of mean `λ T`) has
probability at most `α`. -/
theorem rejects (l : ℝ) (hl : (V.data.bound : ℝ) ≤ l) :
    (poissonMeasure (Real.toNNReal (l * V.data.exposure))).real
      (Set.Iic V.data.failures) ≤ (V.data.risk : ℝ) := by
  have hT : (0 : ℝ) < V.data.exposure := by exact_mod_cast V.pos.1
  have h0 : 0 ≤ V.data.bound * V.data.exposure := mul_nonneg V.pos.2 V.pos.1.le
  refine Statistics.poissonMeasure_Iic_le_of_le h0 (by exact_mod_cast V.tail) _ ?_
  rw [Real.coe_toNNReal']
  push_cast
  exact le_max_of_le_left (mul_le_mul_of_nonneg_right hl hT.le)

end Englib.Cert.VerifiedFailureRateBound
