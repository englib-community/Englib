/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.Contingency
public import Englib.Practice.Contingency

/-!
# Risk reserve certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRiskReserve.reserve_nonneg`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- The reserve is not negative. -/
theorem VerifiedRiskReserve.reserve_nonneg (V : VerifiedRiskReserve) : 0 ≤ V.R := by
  have h_V_ok := V.ok
  simp only [Englib.Contingency.expectedQ_eq] at h_V_ok
  exact (Contingency.expected_nonneg (fun i => (h_V_ok.1 i).1) (fun i =>
      (h_V_ok.1 i).2.2)).trans h_V_ok.2

end Englib.Cert
