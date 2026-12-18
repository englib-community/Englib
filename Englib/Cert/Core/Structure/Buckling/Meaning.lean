/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Structure.Buckling
public import Englib.Core.Structure.Stability
public import Englib.Core.Elementary.RatAbs

/-!
# Buckling certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBuckling.stable`.
* `Cert.VerifiedBuckling.required_stable`.
* `Cert.VerifiedBuckling.unstable`.
* `Cert.VerifiedBuckling.second_order`.
-/

@[expose] public section

open Englib.Run Englib.Cert Matrix

namespace Englib.Cert

/-- The check, in Mathlib's words. -/
theorem VerifiedBuckling.ok' (V : VerifiedBuckling) :
    Stability.LDLCert (MatQ.asMat V.K) (MatQ.asMat V.L0) V.D0 ∧
      Stability.LDLCert (MatQ.asMat V.K - V.factor • MatQ.asMat V.B) (MatQ.asMat V.L1) V.D1 ∧
      0 ≤ V.factor ∧ (V.hasTrial = true → 0 < quadForm (MatQ.asMat V.B) V.x) ∧
      0 ≤ V.required ∧ V.required ≤ V.factor := by
  have h := V.ok
  simp only [Stability.ldlCertQ_iff, MatQ.sub_eq, MatQ.smul_eq, MatQ.quad_eq] at h
  exact h

/-- The second-order check, in Mathlib's words. -/
theorem VerifiedBuckling.ok2' (V : VerifiedBuckling) (h : V.hasSecond = true) :
    0 ≤ V.level ∧ V.level ≤ V.factor ∧
      (MatQ.asMat V.K - V.level • MatQ.asMat V.B) *ᵥ V.u = V.f ∧ ∀ i, |V.u i| ≤ V.limit := by
  obtain ⟨h0, h1, he, hl⟩ := V.ok2 h
  simp only [MatQ.mulVec_eq, MatQ.sub_eq, MatQ.smul_eq] at he
  exact ⟨h0, h1, funext he, fun i => (Rat.abs_eq_abs _).symm.trans_le (hl i)⟩

/-- **Stable at every load factor from `0` to `factor`.** -/
theorem VerifiedBuckling.stable (V : VerifiedBuckling) {μ : ℚ} (h0 : 0 ≤ μ) (h1 : μ ≤ V.factor) :
    Stability.StableAt (MatQ.asMat V.K) (MatQ.asMat V.B) μ :=
  Stability.stable_between V.ok'.1.posDef V.ok'.2.1.posDef h0 h1

/-- Stable at the required factor. -/
theorem VerifiedBuckling.required_stable (V : VerifiedBuckling) :
    Stability.StableAt (MatQ.asMat V.K) (MatQ.asMat V.B) V.required :=
  V.stable V.ok'.2.2.2.2.1 V.ok'.2.2.2.2.2

/-- **Not stable at the Rayleigh quotient of the trial shape or above.** -/
theorem VerifiedBuckling.unstable (V : VerifiedBuckling) (h : V.hasTrial = true) {μ : ℚ}
    (hμ : quadForm (MatQ.asMat V.K) V.x / quadForm (MatQ.asMat V.B) V.x ≤ μ) :
    ¬ Stability.StableAt (MatQ.asMat V.K) (MatQ.asMat V.B) μ :=
  Stability.not_stable_of_rayleigh (V.ok'.2.2.2.1 h) hμ

/-- **Every solution of the second-order equation `(K − level · KG) v = f` is the certified
displacement, so it is within the limit.** -/
theorem VerifiedBuckling.second_order (V : VerifiedBuckling) (h : V.hasSecond = true)
    {v : Fin V.n → ℚ} (hv : (MatQ.asMat V.K - V.level • MatQ.asMat V.B) *ᵥ v = V.f) :
    v = V.u ∧ ∀ i, |v i| ≤ V.limit := by
  obtain ⟨h0, h1, he, hl⟩ := V.ok2' h
  have e : v = V.u := (V.stable h0 h1).eq_of_mulVec_eq (hv.trans he.symm)
  exact ⟨e, fun i => e ▸ hl i⟩

end Englib.Cert
