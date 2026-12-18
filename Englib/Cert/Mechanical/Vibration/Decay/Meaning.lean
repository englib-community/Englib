/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Vibration.Decay
public import Englib.Mechanical.Vibration.Decay

/-!
# Vibration-decay certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDecay.sq_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- The system of a verified certificate, as Mathlib matrices. -/
abbrev VerifiedDecay.sys (V : VerifiedDecay) : LinearVibration (Fin V.n) ℚ := ⟨V.M, V.C, V.K⟩

/-- The system over `ℝ`. -/
def VerifiedDecay.real (V : VerifiedDecay) : LinearVibration (Fin V.n) ℝ :=
  ⟨V.sys.M.map Rat.cast, V.sys.C.map Rat.cast, V.sys.K.map Rat.cast⟩

/-- `Minv · M = I`, in Mathlib's words. -/
theorem VerifiedDecay.hM' (V : VerifiedDecay) : MatQ.asMat V.Minv * V.sys.M = 1 := by
  have h := MatQ.same_iff.1 V.hM
  rw [MatQ.mul_eq, MatQ.one_eq] at h
  exact h

/-- The certificate's check, in the model's words. -/
theorem VerifiedDecay.valid' (V : VerifiedDecay) :
    V.cert.toCert.Valid (LinearVibration.firstOrder (MatQ.asMat V.Minv) V.sys) := by
  have h := CTLyapunovCertQ.valid_iff.1 V.valid
  rwa [LinearVibration.firstOrderQ_eq V.Minv V.sys] at h

/-- **Decay of every free vibration**: `x i (t)² ≤ e^{−2αt} V(z(0)) / ε` for
`t ≥ 0`, with `V(z) = zᵀ P z` and the certified `α`, `ε`. -/
theorem VerifiedDecay.sq_le (V : VerifiedDecay) {x v : ℝ → Fin V.n → ℝ}
    (h : V.real.IsSolution x v) {t : ℝ} (ht : 0 ≤ t) (i : Fin V.n) :
    x t i ^ 2 ≤ Real.exp (-(2 * (V.cert.alpha : ℝ)) * t) *
      quadForm (V.cert.toCert.P.map Rat.cast) (LinearVibration.state x v 0) / (V.cert.eps : ℝ) := by
  have hM : (MatQ.asMat V.Minv).map (Rat.cast : ℚ → ℝ) * V.real.M = 1 := by
    have e : (MatQ.asMat V.Minv * MatQ.asMat V.M).map (Rat.castHom ℝ) =
        (1 : Matrix (Fin V.n) (Fin V.n) ℚ).map (Rat.castHom ℝ) := by
      rw [← V.hM']
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at e
    simp only [Rat.coe_castHom] at e
    exact e
  have hc := V.valid'.map_rat
  rw [LinearVibration.firstOrder_map] at hc
  exact LinearVibration.decay_sq_le hM hc h ht i

end Englib.Cert
