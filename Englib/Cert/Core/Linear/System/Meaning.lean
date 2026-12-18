/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Linear.System
public import Englib.Core.Linear.VerifiedSolve

/-!
# Linear system certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLinearSystem.near`.
* `Cert.VerifiedLinearSystem.exact`.
-/

@[expose] public section

open Englib.Run Englib.Cert Matrix

namespace Englib.Cert

/-- The check, in Mathlib's words. -/
theorem VerifiedLinearSystem.ok' (V : VerifiedLinearSystem) :
    VerifiedSolve.RowSumLe (1 - MatQ.asMat V.R * MatQ.asMat V.K) V.q ∧ V.q < 1 ∧
      (∀ i, |(MatQ.asMat V.R *ᵥ (V.f - MatQ.asMat V.K *ᵥ V.v)) i| ≤ V.ρ) ∧
      ∀ i, |V.v i| + V.ρ / (1 - V.q) ≤ V.lim i :=
  VerifiedSolve.solveOk_iff.1 V.ok

/-- Every solution of `K u = f` is within `ρ / (1 − q)` of `v`, entry by entry. -/
theorem VerifiedLinearSystem.near (V : VerifiedLinearSystem) {u : Fin V.n → ℚ}
    (hu : MatQ.asMat V.K *ᵥ u = V.f) (i : Fin V.n) : |u i - V.v i| ≤ V.ρ / (1 - V.q) :=
  VerifiedSolve.error_bound V.ok'.1 V.ok'.2.1 hu V.ok'.2.2.1 i

/-- **The exact solution exists, every entry is within `ρ / (1 − q)` of `v`, and within its
limit.** -/
theorem VerifiedLinearSystem.exact (V : VerifiedLinearSystem) :
    ∃ u, MatQ.asMat V.K *ᵥ u = V.f ∧ ∀ i, |u i - V.v i| ≤ V.ρ / (1 - V.q) ∧ |u i| ≤ V.lim i := by
  obtain ⟨u, hu, hb⟩ := VerifiedSolve.exists_solution V.ok'.1 V.ok'.2.1 V.ok'.2.2.1
  refine ⟨u, hu, fun i => ⟨hb i, ?_⟩⟩
  calc |u i| = |(u i - V.v i) + V.v i| := by rw [sub_add_cancel]
    _ ≤ |u i - V.v i| + |V.v i| := abs_add_le _ _
    _ ≤ V.ρ / (1 - V.q) + |V.v i| := add_le_add_left (hb i) _
    _ = |V.v i| + V.ρ / (1 - V.q) := add_comm _ _
    _ ≤ V.lim i := V.ok'.2.2.2 i

end Englib.Cert
