/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Resources.Nuclear.Decay
public import Englib.Resources.Nuclear.Decay

/-!
# Radioactive-decay certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRadioDecay.below`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **After the wait, what is left is at most the limit.** -/
theorem VerifiedRadioDecay.below (V : VerifiedRadioDecay) :
    ∑ i, (V.A₀ i : ℝ) * (2 : ℝ) ^ (-(V.wait / V.T i : ℝ)) ≤ V.limit := by
  have h_V_ok := V.ok
  simp only [Englib.Decay.CheckQ_eq] at h_V_ok
  exact Decay.total_le h_V_ok

end Englib.Cert
