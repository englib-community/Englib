/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.Sector.Popov
public import Englib.Control.Sector.Popov

/-!
# Popov: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPopov.sq_le_inv`.
* `Cert.VerifiedPopov.tendsto_zero`.
-/

@[expose] public section

open Englib.Run Englib.Cert Matrix

namespace Englib.Cert

/-- `P · P⁻¹ = 1`, in Mathlib's words. -/
theorem VerifiedPopov.Pinv_spec' (V : VerifiedPopov) :
    V.cert.toCert.P * MatQ.asMat V.Pinv = 1 := by
  have h := MatQ.same_iff.1 V.Pinv_spec
  rw [MatQ.mul_eq, MatQ.one_eq] at h
  exact h

/-- Every real motion `ẋ = A x + B f(C x)` with continuous `fᵢ` in the sectors `[0, kᵢ]` obeys
`x(t)ᵢ² ≤ (P⁻¹)ᵢᵢ e^{−2αt} x(0)ᵀ Q x(0)` for `t ≥ 0`, `Q = P + Cᵀ diag(ηᵢ kᵢ) C`. -/
theorem VerifiedPopov.sq_le_inv (V : VerifiedPopov) {f : Fin V.m → ℝ → ℝ}
    (hfc : ∀ i, Continuous (f i)) (hf : ∀ i s, InSector 0 (V.cert.k i : ℝ) s (f i s))
    {x : ℝ → Fin V.n → ℝ}
    (hx : ∀ t, HasDerivAt x
      (V.G.toLure.castRat.step (x t)
        (fun i => f i ((V.G.toLure.castRat.C *ᵥ x t) i))) t) {t : ℝ} (ht : 0 ≤ t) (i : Fin V.n) :
    x t i ^ 2 ≤ (V.Pinv i i : ℝ) * (Real.exp (-(2 * (V.cert.alpha : ℝ)) * t) *
      quadForm (Lure.popovBound V.G.toLure.castRat V.cert.toCert.castRat.P V.cert.toCert.castRat.eta
        V.cert.toCert.castRat.k) (x 0)) := by
  have hG : V.cert.toCert.P.map (Rat.cast : ℚ → ℝ) *
      (MatQ.asMat V.Pinv).map (Rat.cast : ℚ → ℝ) = 1 := by
    have e := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) V.Pinv_spec'
    simpa [RingHom.map_mul] using e
  exact (PopovCertQ.valid_iff.1 V.valid).map_rat.sq_le_inv hfc hf hG hx ht i

/-- Every such motion goes to `0`. -/
theorem VerifiedPopov.tendsto_zero (V : VerifiedPopov) {f : Fin V.m → ℝ → ℝ}
    (hfc : ∀ i, Continuous (f i)) (hf : ∀ i s, InSector 0 (V.cert.k i : ℝ) s (f i s))
    {x : ℝ → Fin V.n → ℝ}
    (hx : ∀ t, HasDerivAt x
      (V.G.toLure.castRat.step (x t)
        (fun i => f i ((V.G.toLure.castRat.C *ᵥ x t) i))) t) (i : Fin V.n) :
    Filter.Tendsto (fun t => x t i) Filter.atTop (nhds 0) :=
  (PopovCertQ.valid_iff.1 V.valid).map_rat.tendsto_zero hfc hf hx i

end Englib.Cert
