/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.Quality
public import Englib.Manufacturing.Quality

/-!
# Sampling certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSampling.risks`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Good batches are rarely refused and bad ones rarely accepted.** -/
theorem VerifiedSampling.risks (V : VerifiedSampling) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (p ≤ V.data.good → 1 - Quality.accept V.data.size V.data.allowed p ≤ V.data.refuse) ∧
      (V.data.bad ≤ p → Quality.accept V.data.size V.data.allowed p ≤ V.data.miss) :=
  Quality.Plan.ok (V.data.CheckQ_eq ▸ V.ok) h0 h1

end Englib.Cert
