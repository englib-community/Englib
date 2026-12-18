/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Structure.PlasticCollapse
public import Englib.Core.Structure.LimitAnalysis

/-!
# Plastic collapse certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPlasticCollapse.carries`.
* `Cert.VerifiedPlasticCollapse.bracket`.
-/

@[expose] public section

open Englib.Run Englib.Cert Matrix

namespace Englib.Cert

/-- The check, in Mathlib's words. -/
theorem VerifiedPlasticCollapse.ok' (V : VerifiedPlasticCollapse) :
    LimitAnalysis.Static (MatQ.asMat V.A) V.c V.p V.μ V.s ∧ (∀ k, 0 ≤ V.c k) ∧ 0 ≤ V.req ∧
      V.req ≤ V.μ ∧ 0 < V.p ⬝ᵥ V.v := by
  have h := V.ok
  rw [LimitAnalysis.staticQ_iff, MatQ.dot_eq] at h
  exact h

/-- The factor of the mechanism, in Mathlib's words. -/
theorem VerifiedPlasticCollapse.upper_eq (V : VerifiedPlasticCollapse) :
    V.upper = LimitAnalysis.dissipation (MatQ.asMat V.A) V.c V.v / (V.p ⬝ᵥ V.v) := by
  rw [VerifiedPlasticCollapse.upper, LimitAnalysis.dissipationQ_eq, MatQ.dot_eq]

/-- **The required load factor is carried**: forces within capacity balance `req × p`. -/
theorem VerifiedPlasticCollapse.carries (V : VerifiedPlasticCollapse) :
    ∃ s', LimitAnalysis.Static (MatQ.asMat V.A) V.c V.p V.req s' := by
  obtain ⟨hs, hc, h0, hle, -⟩ := V.ok'
  rcases h0.lt_or_eq with hpos | hzero
  · have hμ : 0 < V.μ := hpos.trans_le hle
    have key := hs.scale hc (t := V.req / V.μ) (div_nonneg h0 hμ.le)
      ((div_le_one hμ).2 hle)
    rw [div_mul_cancel₀ _ hμ.ne'] at key
    exact ⟨_, key⟩
  · have key := hs.scale hc (t := 0) le_rfl zero_le_one
    rw [zero_mul, hzero] at key
    exact ⟨_, key⟩

/-- **No static load factor exceeds the factor of the mechanism.** -/
theorem VerifiedPlasticCollapse.bracket (V : VerifiedPlasticCollapse) {μ' : ℚ} {s' : Fin V.m → ℚ}
    (h : LimitAnalysis.Static (MatQ.asMat V.A) V.c V.p μ' s') : μ' ≤ V.upper := by
  rw [V.upper_eq]
  exact LimitAnalysis.le_kinematic h V.ok'.2.2.2.2

end Englib.Cert
