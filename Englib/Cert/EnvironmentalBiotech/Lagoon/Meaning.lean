/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.EnvironmentalBiotech.Lagoon
public import Englib.EnvironmentalBiotech.Lagoon

/-!
# Treatment lagoon certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLagoon.out_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The outflow is at most the target**, for this detention time and any longer one. -/
theorem VerifiedLagoon.out_le (V : VerifiedLagoon) {τ' : ℚ} (h : V.tau ≤ τ') :
    Lagoon.out V.C0 V.k τ' ≤ V.Ct := by
  obtain ⟨hC, hk, hτ, ht⟩ := V.ok
  refine le_trans ?_ ht
  unfold Lagoon.out
  exact div_le_div_of_nonneg_left hC (by positivity)
    (by have := mul_le_mul_of_nonneg_left h hk; linarith)

end Englib.Cert
