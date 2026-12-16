/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.Amdahl
public import Englib.Electronics.Parallel

/-!
# Parallel speed-up certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedAmdahl.speedup_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The speed-up is at least the claim**; the claim is at most `n` and at most `1 / (1 − p)`. -/
theorem VerifiedAmdahl.speedup_ge (V : VerifiedAmdahl) :
    V.s ≤ Parallel.speedup V.p V.n ∧ V.s ≤ V.n ∧ V.s ≤ 1 / (1 - V.p) := by
  obtain ⟨h0, h1, hn, hs⟩ := V.ok
  exact ⟨hs, hs.trans (Parallel.speedup_le_n h1.le hn),
    hs.trans (Parallel.speedup_le_inv h0 h1 (by linarith))⟩

end Englib.Cert
