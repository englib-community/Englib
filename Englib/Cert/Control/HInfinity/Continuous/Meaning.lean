/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.HInfinity.Continuous
public import Englib.Control.HInfinity.Continuous

/-!
# Continuous-time bounded-real certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCTBoundedReal.gain_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert Matrix Englib.StateSpace

namespace Englib.Cert

/-- For the real system (the checked rational one, cast to `ℝ`), from rest, every continuous
disturbance `w` and every horizon `T ≥ 0` give `∫₀ᵀ |z|² ≤ γ² ∫₀ᵀ |w|²`. -/
theorem VerifiedCTBoundedReal.gain_le (V : VerifiedCTBoundedReal) {w : ℝ → Fin V.m → ℝ}
    (hwc : Continuous w) {x : ℝ → Fin V.n → ℝ} (hx : V.G.toDLTI.castRat.IsSolution w x)
    (h0 : x 0 = 0) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T,
        V.G.toDLTI.castRat.output (x t) (w t) ⬝ᵥ V.G.toDLTI.castRat.output (x t) (w t) ≤
      (V.cert.gamma2 : ℝ) * ∫ t in (0 : ℝ)..T, w t ⬝ᵥ w t :=
  (BoundedRealCertQ.CTValid_iff.1 V.valid).map_rat.gain_le hwc hx h0 hT

end Englib.Cert
