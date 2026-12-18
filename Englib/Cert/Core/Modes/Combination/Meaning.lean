/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Modes.Combination
public import Englib.Core.Modes.Combination

/-!
# Modal combination certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedModalCombination.mem`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

open ModalCombination

namespace VerifiedModalCombination

variable (V : VerifiedModalCombination)

/-- The combined value of a quantity by the certificate's rule (a real number). -/
noncomputable def value (R : ModalResponse) : ℝ :=
  if V.cqc then √(cqcSq (V.ζ : ℝ) (fun i => (freqOf V.ω R i : ℝ)) fun i => (peaksOf R i : ℝ))
  else √(srssSq fun i => (peaksOf R i : ℝ))

/-- **Each combined value lies between its claimed bounds**: `lower ≤ value ≤ upper`. For CQC,
the correlations are Der Kiureghian's (`ModalCombination.rho`) with the certificate's damping
and frequencies. That the rule estimates the peak of the total response is not claimed. -/
theorem mem {R : ModalResponse} (hR : R ∈ V.responses) :
    (R.lower : ℝ) ≤ V.value R ∧ V.value R ≤ R.upper := by
  have h := V.valid R hR
  unfold ResponseOK at h
  simp only [upperSumQ_eq, lowerSumQ_eq, loBound_eq, hiBound_eq, Fin.sum_ofFn] at h
  unfold value
  split_ifs at h ⊢
  · exact ⟨le_sqrt_cqcSq h.1 h.2.1 h.2.2.2.2, sqrt_cqcSq_le h.1 h.2.1 h.2.2.1 h.2.2.2.1⟩
  · exact ⟨le_sqrt_srssSq h.2.2, sqrt_srssSq_le h.1 h.2.1⟩

end VerifiedModalCombination

end Englib.Cert
