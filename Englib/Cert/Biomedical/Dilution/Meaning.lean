/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.Dilution
public import Englib.Biomedical.Dilution

/-!
# Indicator dilution certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDilution.flow_le_of_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Samples at least as high give a flow at most the largest value.** -/
theorem VerifiedDilution.flow_le_of_ge (V : VerifiedDilution) {c' : Fin V.n → ℚ}
    (h : ∀ i, V.c i ≤ c' i) : Dilution.flow V.m V.Δt c' ≤ V.hi := by
  have h_V_ok := V.ok
  simp only [DilutionCheck, Englib.Dilution.areaQ_eq, Englib.Dilution.flowQ_eq] at h_V_ok
  exact (Dilution.flow_anti h_V_ok.1 h_V_ok.2.1 h_V_ok.2.2.1 h).trans h_V_ok.2.2.2.2

end Englib.Cert
