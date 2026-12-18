/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.FixedPoint
public import Englib.Control.FixedPoint

/-!
# Fixed-point controller certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFixedPoint.safe`.
-/

@[expose] public section

open Englib.Run Englib.Cert Matrix Finset

namespace Englib.Cert

/-- The controller of a verified certificate. -/
abbrev VerifiedFixedPoint.F (V : VerifiedFixedPoint) :
    FixedPoint.Controller (Fin V.n) (Fin V.m) ℚ :=
  ⟨V.gain, V.scale, V.step, V.measErr, V.cmdErr⟩

/-- The plant state matrix, as a Mathlib matrix. -/
abbrev VerifiedFixedPoint.Am (V : VerifiedFixedPoint) : Matrix (Fin V.n) (Fin V.n) ℚ := V.A

/-- The plant input matrix, as a Mathlib matrix. -/
abbrev VerifiedFixedPoint.Bm (V : VerifiedFixedPoint) : Matrix (Fin V.n) (Fin V.m) ℚ := V.B

/-- The ellipsoid is valid for the exact loop, in the model's words. -/
theorem VerifiedFixedPoint.valid' (V : VerifiedFixedPoint) :
    V.cert.toCert.Valid (FixedPoint.loop V.Am V.Bm V.F) := by
  have h := InvariantEllipsoidCertQ.valid_iff.1 V.valid
  rwa [FixedPoint.gainQ'_eq V.F, FixedPoint.loopQ_eq] at h

/-- `μ` covers the error of the commands, in the model's words. -/
theorem VerifiedFixedPoint.hmu' (V : VerifiedFixedPoint) :
    ∑ i, V.F.errBound i ^ 2 ≤ V.cert.toCert.mu := by
  have h := V.hmu
  have e : ∀ i, FixedPoint.errBoundQ V.F.gainQ V.measErr V.cmdErr i = V.F.errBound i :=
    FixedPoint.errBoundQ_eq V.F
  rw [FixedPoint.gainQ'_eq V.F, List.sum_ofFn] at h
  simp only [e] at h
  exact h

/-- No step is zero. -/
theorem VerifiedFixedPoint.hs' (V : VerifiedFixedPoint) (j : Fin V.n) : V.F.step j ≠ 0 := V.hs j

/-- Limit `j` is state `j`. -/
theorem VerifiedFixedPoint.hH' (V : VerifiedFixedPoint) (j : Fin V.n) :
    V.cert.toCert.H j = Pi.single j 1 := by
  funext i
  simp only [InvariantEllipsoidCertQ.toCert, V.hH j, Pi.single_apply]

/-- Its bound is `X_j²`. -/
theorem VerifiedFixedPoint.hb' (V : VerifiedFixedPoint) (j : Fin V.n) :
    V.cert.toCert.b2 j = V.X j ^ 2 := V.hb j

/-- Every reading fits, in the model's words. -/
theorem VerifiedFixedPoint.hmeas' (V : VerifiedFixedPoint) (j : Fin V.n) :
    (V.X j + V.F.measErr j) / |V.F.step j| ≤ intMax V.measBits := by
  simpa only [Rat.abs_eq_abs] using V.hmeas j

/-- Every accumulator fits, in the model's words. -/
theorem VerifiedFixedPoint.hacc' (V : VerifiedFixedPoint) (i : Fin V.m) :
    ∑ j, |(V.F.gain i j : ℚ)| * ((V.X j + V.F.measErr j) / |V.F.step j|) ≤
      intMax V.accBits := by
  simpa only [Rat.abs_eq_abs, List.sum_ofFn] using V.hacc i

/-- The controller read in `ℝ`. -/
def VerifiedFixedPoint.Fr (V : VerifiedFixedPoint) : FixedPoint.Controller (Fin V.n) (Fin V.m) ℝ :=
  ⟨V.F.gain, V.F.scale, fun j => V.F.step j, fun j => V.F.measErr j, V.F.cmdErr⟩

/-- **Safe at every step**: for every real motion `x[k+1] = A x[k] + B u[k]` that starts in the
ellipsoid, with every command computed by the controller within its error bounds from integer
readings `y[k]`: at every step `k`, each state is within its bound, each reading fits in a
signed integer of `measBits` bits and each accumulator in one of `accBits` bits. -/
theorem VerifiedFixedPoint.safe (V : VerifiedFixedPoint) {x : ℕ → Fin V.n → ℝ}
    {y : ℕ → Fin V.n → ℤ} {u : ℕ → Fin V.m → ℝ}
    (hx : ∀ k, x (k + 1) = V.Am.map (Rat.cast : ℚ → ℝ) *ᵥ x k + V.Bm.map Rat.cast *ᵥ u k)
    (hu : ∀ k, V.Fr.Computes (x k) (y k) (u k))
    (h0 : quadForm (V.cert.toCert.P.map (Rat.cast : ℚ → ℝ)) (x 0) ≤ 1) (k : ℕ) :
    (∀ j, |x k j| ≤ V.X j) ∧ (∀ j, |(y k j : ℝ)| ≤ intMax V.measBits) ∧
      ∀ i, |(V.Fr.acc (y k) i : ℝ)| ≤ intMax V.accBits := by
  have eL : FixedPoint.loop (V.Am.map Rat.cast) (V.Bm.map Rat.cast) V.Fr =
      StateSpace.InvariantEllipsoidCert.mapSys ℝ (FixedPoint.loop V.Am V.Bm V.F) := by
    simp only [FixedPoint.loop, StateSpace.InvariantEllipsoidCert.mapSys, Matrix.map_zero,
      Rat.cast_zero, StateSpace.mk.injEq, and_true]
    ext a b
    simp [Matrix.mul_apply, FixedPoint.Controller.gainQ, Fr]
  have hv := V.valid'.map_rat (L := ℝ)
  rw [← eL] at hv
  have hmu : ∑ i, V.Fr.errBound i ^ 2 ≤ (V.cert.toCert.mapRat ℝ).mu := by
    have := V.hmu'
    have e : ∑ i, V.Fr.errBound i ^ 2 = ((∑ i, V.F.errBound i ^ 2 : ℚ) : ℝ) := by
      simp [FixedPoint.Controller.errBound, FixedPoint.Controller.gainQ, Fr]
    rw [e]
    simpa [StateSpace.InvariantEllipsoidCert.mapRat] using (by exact_mod_cast this :
      ((∑ i, V.F.errBound i ^ 2 : ℚ) : ℝ) ≤ (V.cert.toCert.mu : ℝ))
  have hs : ∀ j, V.Fr.step j ≠ 0 := fun j => by simpa [Fr] using V.hs' j
  have hxk : ∀ j, |x k j| ≤ V.X j := fun j => by
    have h := FixedPoint.limit_le hv hmu hs hx hu
      (by simpa [StateSpace.InvariantEllipsoidCert.mapRat] using h0) j k
    have hH : (V.cert.toCert.mapRat ℝ).H j = Pi.single j 1 := by
      ext i
      simp only [StateSpace.InvariantEllipsoidCert.mapRat, V.hH' j]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hH] at h
    have hb : (V.cert.toCert.mapRat ℝ).b2 j = (V.X j : ℝ) ^ 2 := by
      simp [StateSpace.InvariantEllipsoidCert.mapRat, V.hb' j]
    rw [hb] at h
    exact FixedPoint.abs_le_of_single_sq_le (by exact_mod_cast V.hX j) h
  refine ⟨hxk, fun j => ?_, fun i => ?_⟩
  · refine (FixedPoint.Controller.reading_le hs (hu k) (X := fun j => (V.X j : ℝ)) hxk j).trans ?_
    have := V.hmeas' j
    have e : ((V.X j : ℝ) + V.Fr.measErr j) / |V.Fr.step j| =
        (((V.X j + V.F.measErr j) / |V.F.step j| : ℚ) : ℝ) := by simp [Fr]
    rw [e]
    exact_mod_cast this
  · refine (FixedPoint.Controller.acc_le hs (hu k) (X := fun j => (V.X j : ℝ)) hxk i).trans ?_
    have := V.hacc' i
    have e : ∑ j, |(V.Fr.gain i j : ℝ)| * (((V.X j : ℝ) + V.Fr.measErr j) / |V.Fr.step j|) =
        ((∑ j, |(V.F.gain i j : ℚ)| * ((V.X j + V.F.measErr j) / |V.F.step j|) : ℚ) : ℝ) := by
      simp [Fr]
    rw [e]
    exact_mod_cast this

end Englib.Cert
