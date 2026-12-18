/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.Sector.Continuous
public import Englib.Control.Sector.Continuous

/-!
# Continuous: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCTSector.sq_le_inv`.
* `Cert.VerifiedCTSector.tendsto_zero`.
-/

@[expose] public section

open Englib.Run Englib.Cert Matrix

namespace Englib.Cert

/-- `P · P⁻¹ = 1`, in Mathlib's words. -/
theorem VerifiedCTSector.Pinv_spec' (V : VerifiedCTSector) :
    V.cert.toCert.P * MatQ.asMat V.Pinv = 1 := by
  have h := MatQ.same_iff.1 V.Pinv_spec
  rw [MatQ.mul_eq, MatQ.one_eq] at h
  exact h

/-- Every real motion `ẋ(t) = A x(t) + B φ(t)` whose nonlinearities stay in their sectors at
every time obeys `x(t)ᵢ² ≤ (P⁻¹)ᵢᵢ e^{−2αt} V(x(0))` for `t ≥ 0`, whatever the nonlinearity
(it may change with time). -/
theorem VerifiedCTSector.sq_le_inv (V : VerifiedCTSector) {x : ℝ → Fin V.n → ℝ}
    {φ : ℝ → Fin V.m → ℝ} (hx : ∀ t, HasDerivAt x (V.G.toLure.castRat.step (x t) (φ t)) t)
    (hφ : ∀ t i, InSector (V.cert.a i : ℝ) (V.cert.b i) ((V.G.toLure.castRat.C *ᵥ x t) i) (φ t i))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin V.n) :
    x t i ^ 2 ≤ (V.Pinv i i : ℝ) * (Real.exp (-(2 * (V.cert.alpha : ℝ)) * t) *
      quadForm (V.cert.toCert.P.map (Rat.cast : ℚ → ℝ)) (x 0)) := by
  have hG : V.cert.toCert.P.map (Rat.cast : ℚ → ℝ) *
      (MatQ.asMat V.Pinv).map (Rat.cast : ℚ → ℝ) = 1 := by
    have e := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) V.Pinv_spec'
    simpa [RingHom.map_mul] using e
  exact (CTSectorCertQ.valid_iff.1 V.valid).map_rat.sq_le_inv hG hx hφ ht i

/-- Every such motion goes to `0`. -/
theorem VerifiedCTSector.tendsto_zero (V : VerifiedCTSector) {x : ℝ → Fin V.n → ℝ}
    {φ : ℝ → Fin V.m → ℝ} (hx : ∀ t, HasDerivAt x (V.G.toLure.castRat.step (x t) (φ t)) t)
    (hφ : ∀ t i, InSector (V.cert.a i : ℝ) (V.cert.b i) ((V.G.toLure.castRat.C *ᵥ x t) i) (φ t i))
    (i : Fin V.n) : Filter.Tendsto (fun t => x t i) Filter.atTop (nhds 0) :=
  (CTSectorCertQ.valid_iff.1 V.valid).map_rat.tendsto_zero hx hφ i

end Englib.Cert
