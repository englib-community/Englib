/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.FixedPoint.Defs
public import Englib.Control.InvariantEllipsoid
public import Englib.Core.MatQ
public import Englib.Core.Elementary.RatAbs

/-!
# State feedback computed with integers (fixed point)

A digital controller rarely computes `u = K x` with exact numbers. It reads each state as an
integer `y_j` (an analog-to-digital converter, or a fixed-point variable), with
`x_j ≈ s_j y_j` for a step `s_j`; it multiplies by integer gains and adds in an integer
accumulator, `acc_i = Σ_j g_ij y_j`; and it scales the result into a command,
`u_i ≈ c · acc_i`, rounding on the way. This module bounds what that does to the loop.

**Errors as a disturbance.** If every reading is within `e_j` of the state
(`|s_j y_j − x_j| ≤ e_j`) and every command within `e_u` of the scaled accumulator
(`|u_i − c · acc_i| ≤ e_u`), then `u = K_q x + w`, with the effective gain
`K_q = c g_ij / s_j` and `|w_i| ≤ δ_i = Σ_j |K_q ij| e_j + e_u`. The plant
`x[k+1] = A x[k] + B u[k]` is then the exact loop `A + B K_q` driven by `w`, with
`|w|² ≤ Σ_i δ_i²`.

**A safe region.** An invariant-ellipsoid certificate for that loop
(`StateSpace.InvariantEllipsoidCert`) with `μ ≥ Σ_i δ_i²` keeps every motion that starts in the
ellipsoid inside it, at every step, whatever the rounding does within its bounds. With one limit
per state (`|x_j| ≤ X_j`), the readings and the accumulators are bounded too:
`|y_j| ≤ (X_j + e_j) / |s_j|` and `|acc_i| ≤ Σ_j |g_ij| (X_j + e_j) / |s_j|`. When those bounds
fit in the integer types, **nothing overflows, at any step**.

## Main definitions

* `FixedPoint.Controller`: integer gains, the scales and the error bounds.
* `FixedPoint.Controller.Computes`: what the implementation guarantees at one step.
* `FixedPoint.Controller.gainQ`, `FixedPoint.Controller.errBound`: the effective gain and the
  bound `δ` of the error it makes.
* `FixedPoint.loop`: the exact loop `A + B K_q`, with the error as its input.

## Main statements

* `FixedPoint.Controller.err_le`: a command computed within the bounds is `K_q x` plus at most
  `δ`.
* `FixedPoint.ellipsoid_le`, `FixedPoint.limit_le`: the ellipsoid is kept, and every limit holds,
  at every step.
* `FixedPoint.Controller.reading_le`, `FixedPoint.Controller.acc_le`: bounds of the readings and
  the accumulators from bounds of the states.
* `StateSpace.InvariantEllipsoidCert.Valid.map_rat`: a certificate checked with fractions holds
  over the real numbers.

## Implementation notes

The model is the plant `x[k+1] = A x[k] + B u[k]` with no other disturbance and the
controller's state feedback only (no integrator or filter state). The error bounds `e_j` and
`e_u` are inputs: for rounding to nearest they are half a step, for truncation a whole step;
they must also cover sensor errors. That the code computes the accumulator exactly in its
integer type (no overflow) is what the bounds of this module show, given the width of that type;
that the compiled code computes what its source says is a separate question.

## Tags

fixed point, quantisation, overflow, digital controller, invariant ellipsoid

## Summary

- Contents: state feedback computed with integers: readings with a step, integer gains, an
  integer accumulator, a scaled and rounded command
- Results: the rounding is a bounded disturbance of the exact loop; with an invariant ellipsoid,
  **the states, readings, accumulators and commands stay within bounds at every step** (no
  overflow); certificates checked with fractions hold over the reals

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix Finset

namespace Englib

namespace FixedPoint

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- A state feedback computed with integers: the reading of state `j` is an integer `y_j` with
`x_j ≈ step j * y_j`; the accumulator is `Σ_j gain i j * y_j` (exact, in an integer type); the
command is `u_i ≈ scale * acc_i`. The error bounds cover rounding and sensor errors; they are
not derived here. -/
structure Controller (σ ι K : Type) where
  /-- The integer gains. -/
  gain : Matrix ι σ ℤ
  /-- The scale of the command: `u_i ≈ scale * acc_i`. -/
  scale : K
  /-- The step of each reading: `x_j ≈ step j * y_j`. -/
  step : σ → K
  /-- Bound on the error of each reading: `|step j * y_j − x_j| ≤ measErr j`. -/
  measErr : σ → K
  /-- Bound on the error of each command: `|u_i − scale * acc_i| ≤ cmdErr`. -/
  cmdErr : K

namespace Controller

variable (F : Controller σ ι K)

/-- The accumulator of command `i` for the readings `y`: `Σ_j gain i j * y_j`, an integer. -/
def acc (y : σ → ℤ) (i : ι) : ℤ := ∑ j, F.gain i j * y j

/-- What the implementation guarantees at one step: the readings `y` of the state `x` are each
within its error bound, and each command `u_i` is within `cmdErr` of `scale * acc_i`. -/
def Computes (x : σ → K) (y : σ → ℤ) (u : ι → K) : Prop :=
  (∀ j, |F.step j * y j - x j| ≤ F.measErr j) ∧ ∀ i, |u i - F.scale * F.acc y i| ≤ F.cmdErr

/-- The effective gain `K_q`: `scale * gain i j / step j`. -/
def gainQ : Matrix ι σ K := fun i j => F.scale * F.gain i j / F.step j

/-- The bound `δ_i` on the error of command `i`: `Σ_j |K_q ij| * measErr j + cmdErr`. -/
def errBound (i : ι) : K := ∑ j, |F.gainQ i j| * F.measErr j + F.cmdErr

variable {F}

omit [Fintype ι] [DecidableEq σ] [DecidableEq ι] in
/-- **A command computed within the bounds is `K_q x` plus at most `δ`**: with nonzero steps,
`|u_i − (K_q x)_i| ≤ δ_i`. -/
theorem err_le (hs : ∀ j, F.step j ≠ 0) {x : σ → K} {y : σ → ℤ} {u : ι → K}
    (h : F.Computes x y u) (i : ι) : |u i - (F.gainQ *ᵥ x) i| ≤ F.errBound i := by
  have hacc : F.scale * (F.acc y i : K) = ∑ j, F.gainQ i j * (F.step j * y j) := by
    simp only [acc, Int.cast_sum, Int.cast_mul, mul_sum, gainQ]
    exact sum_congr rfl fun j _ => by field_simp [hs j]
  have split : u i - (F.gainQ *ᵥ x) i = (u i - F.scale * F.acc y i) +
      ∑ j, F.gainQ i j * (F.step j * y j - x j) := by
    rw [hacc]
    simp only [mulVec, dotProduct, mul_sub, sum_sub_distrib]
    ring
  rw [split, errBound]
  refine (abs_add_le _ _).trans ?_
  rw [add_comm (∑ j, _)]
  refine add_le_add (h.2 i) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.1 j) (abs_nonneg _)

omit [DecidableEq ι] in
/-- A vector bounded entrywise by `δ` has `|w|² ≤ Σ_i δ_i²`. -/
theorem dot_le_of_abs_le {w δ : ι → K} (h : ∀ i, |w i| ≤ δ i) : w ⬝ᵥ w ≤ ∑ i, δ i ^ 2 := by
  refine sum_le_sum fun i _ => ?_
  have := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  simpa [sq_abs, sq] using this

omit [Fintype ι] [DecidableEq σ] [DecidableEq ι] in
/-- **The readings are bounded by the states**: `|y_j| ≤ (X_j + e_j) / |s_j|` when
`|x_j| ≤ X_j`. -/
theorem reading_le (hs : ∀ j, F.step j ≠ 0) {x : σ → K} {y : σ → ℤ} {u : ι → K}
    (h : F.Computes x y u) {X : σ → K} (hX : ∀ j, |x j| ≤ X j) (j : σ) :
    |(y j : K)| ≤ (X j + F.measErr j) / |F.step j| := by
  have hpos : 0 < |F.step j| := abs_pos.2 (hs j)
  rw [le_div_iff₀ hpos, ← abs_mul, mul_comm]
  have e : F.step j * y j = (F.step j * y j - x j) + x j := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith [h.1 j, hX j])

omit [Fintype ι] [DecidableEq σ] [DecidableEq ι] in
/-- **The accumulators are bounded by the states**:
`|acc_i| ≤ Σ_j |g_ij| (X_j + e_j) / |s_j|` when `|x_j| ≤ X_j`. -/
theorem acc_le (hs : ∀ j, F.step j ≠ 0) {x : σ → K} {y : σ → ℤ} {u : ι → K}
    (h : F.Computes x y u) {X : σ → K} (hX : ∀ j, |x j| ≤ X j) (i : ι) :
    |(F.acc y i : K)| ≤ ∑ j, |(F.gain i j : K)| * ((X j + F.measErr j) / |F.step j|) := by
  simp only [acc, Int.cast_sum, Int.cast_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (reading_le hs h hX j) (abs_nonneg _)

end Controller

/-- The exact loop `x⁺ = (A + B K_q) x + B w`, whose input `w` is the error of the commands. -/
def loop (A : Matrix σ σ K) (B : Matrix σ ι K) (F : Controller σ ι K) : StateSpace K σ ι ι :=
  ⟨A + B * F.gainQ, B, 0, 0⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] [DecidableEq ι] in
/-- The plant driven by the computed command is the exact loop driven by its error:
`A x + B u = (A + B K_q) x + B (u − K_q x)`. -/
theorem loop_step (A : Matrix σ σ K) (B : Matrix σ ι K) (F : Controller σ ι K) (x : σ → K)
    (u : ι → K) : A *ᵥ x + B *ᵥ u = (loop A B F).step x (u - F.gainQ *ᵥ x) := by
  simp only [StateSpace.step, loop, add_mulVec, mulVec_sub, mulVec_mulVec]
  abel

variable {β : Type} [Fintype β]

omit [Fintype β] in
/-- **The ellipsoid is kept at every step**: if the certificate is valid for the exact loop, its
`μ` covers `Σ_i δ_i²`, the plant follows `x[k+1] = A x[k] + B u[k]`, the controller computes
every `u[k]` within its bounds and `x[0]` is in the ellipsoid, then `x[k]` is in it for every
`k`. -/
theorem ellipsoid_le {A : Matrix σ σ K} {B : Matrix σ ι K} {F : Controller σ ι K}
    {c : StateSpace.InvariantEllipsoidCert σ ι β K} (hc : c.Valid (loop A B F))
    (hmu : ∑ i, F.errBound i ^ 2 ≤ c.mu) (hs : ∀ j, F.step j ≠ 0) {x : ℕ → σ → K}
    {y : ℕ → σ → ℤ} {u : ℕ → ι → K} (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hu : ∀ k, F.Computes (x k) (y k) (u k)) (h0 : quadForm c.P (x 0) ≤ 1) (k : ℕ) :
    quadForm c.P (x k) ≤ 1 := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [hx k, loop_step A B F]
    exact hc.step_inv ih ((Controller.dot_le_of_abs_le (Controller.err_le hs (hu k))).trans hmu)

omit [Fintype β] in
/-- **Every limit holds at every step**: under the conditions of `ellipsoid_le`,
`(h_j · x[k])² ≤ b_j²` for every limit `j` and step `k`. -/
theorem limit_le {A : Matrix σ σ K} {B : Matrix σ ι K} {F : Controller σ ι K}
    {c : StateSpace.InvariantEllipsoidCert σ ι β K} (hc : c.Valid (loop A B F))
    (hmu : ∑ i, F.errBound i ^ 2 ≤ c.mu) (hs : ∀ j, F.step j ≠ 0) {x : ℕ → σ → K}
    {y : ℕ → σ → ℤ} {u : ℕ → ι → K} (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hu : ∀ k, F.Computes (x k) (y k) (u k)) (h0 : quadForm c.P (x 0) ≤ 1) (j : β) (k : ℕ) :
    (c.H j ⬝ᵥ x k) ^ 2 ≤ c.b2 j := by
  obtain ⟨hb, hN⟩ := hc.2.2.2.2 j
  have h1 := StateSpace.sq_le_of_limitMatrix hN hb (x k)
  have h2 := ellipsoid_le hc hmu hs hx hu h0 k
  nlinarith [mul_le_mul_of_nonneg_left h2 hb.le]

/-- A bound on a square gives a bound on the value: from `(Pi.single j 1 · x)² ≤ X²` and
`0 ≤ X`, `|x_j| ≤ X`. -/
theorem abs_le_of_single_sq_le {x : σ → K} {j : σ} {X : K} (hX : 0 ≤ X)
    (h : (Pi.single j 1 ⬝ᵥ x) ^ 2 ≤ X ^ 2) : |x j| ≤ X := by
  rw [single_dotProduct, one_mul] at h
  exact abs_le_of_sq_le_sq' h hX |> fun ⟨a, b⟩ => abs_le.2 ⟨a, b⟩

section Bridges

variable {n m : ℕ}

/-- The checker's `gainQ'` (over `ℚ`, in `Defs`, written by hand) is `Controller.gainQ`. -/
theorem gainQ'_eq (F : Controller (Fin n) (Fin m) ℚ) : gainQ' F.gain F.scale F.step = F.gainQ :=
  rfl

/-- The checker's `errBoundQ` (over `ℚ`, in `Defs`, written by hand) is `Controller.errBound`. -/
theorem errBoundQ_eq (F : Controller (Fin n) (Fin m) ℚ) (i : Fin m) :
    errBoundQ F.gainQ F.measErr F.cmdErr i = F.errBound i := by
  simp only [errBoundQ, Controller.errBound, List.sum_ofFn, Rat.abs_eq_abs]

/-- The checker's `loopQ` (over `ℚ`, in `Defs`, written by hand) is `loop`. -/
theorem loopQ_eq (A : Fin n → Fin n → ℚ) (B : Fin n → Fin m → ℚ)
    (F : Controller (Fin n) (Fin m) ℚ) :
    (loopQ A B F.gainQ).toDLTI = loop (MatQ.asMat A) (MatQ.asMat B) F := by
  simp only [loopQ, DLTIQ.toDLTI, loop, MatQ.add_eq]
  rfl

end Bridges

end FixedPoint

namespace StateSpace

namespace InvariantEllipsoidCert

variable {σ ι β : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
variable (L : Type) [Field L] [LinearOrder L] [IsStrictOrderedRing L]

/-- A certificate with rational entries, read in an ordered field `L` (the real numbers). -/
def mapRat (c : InvariantEllipsoidCert σ ι β ℚ) : InvariantEllipsoidCert σ ι β L :=
  ⟨c.P.map (Rat.cast : ℚ → L), c.lam, c.kappa, c.mu, c.L.map Rat.cast, fun i => (c.D i : L),
    fun j i => (c.H j i : L), fun j => (c.b2 j : L), fun j => (c.Lb j).map Rat.cast,
    fun j a => (c.Db j a : L)⟩

/-- A state-space system with rational entries, read in `L`. -/
def mapSys (G : StateSpace ℚ σ ι ι) : StateSpace L σ ι ι :=
  ⟨G.A.map Rat.cast, G.B.map Rat.cast, G.C.map Rat.cast, G.D.map Rat.cast⟩

variable {L}

/-- **A certificate checked with fractions holds over `L`**: its matrices read in `L` are a
valid certificate for the system read in `L`. -/
theorem Valid.map_rat {G : StateSpace ℚ σ ι ι} {c : InvariantEllipsoidCert σ ι β ℚ}
    (h : c.Valid G) : (c.mapRat L).Valid (mapSys L G) := by
  obtain ⟨hM, hl, hk, hsum, hlim⟩ := h
  have eM : invMatrix (mapSys L G) (c.P.map Rat.cast) (c.lam : L) (c.kappa : L) =
      (invMatrix G c.P c.lam c.kappa).map Rat.cast := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [invMatrix, mapSys, Matrix.mul_apply, Matrix.one_apply, apply_ite, Rat.cast_sum,
        Rat.cast_mul]
  refine ⟨?_, by simpa [mapRat] using hl, by simpa [mapRat] using hk,
    by simpa [mapRat] using (by exact_mod_cast hsum : ((c.lam + c.kappa * c.mu : ℚ) : L) ≤ 1),
    fun j => ?_⟩
  · simpa [mapRat, eM] using hM.map_rat (K := L)
  · obtain ⟨hb, hN⟩ := hlim j
    refine ⟨by simpa [mapRat] using hb, ?_⟩
    have eN : limitMatrix (c.P.map (Rat.cast : ℚ → L)) (fun i => (c.H j i : L)) (c.b2 j : L) =
        (limitMatrix c.P (c.H j) (c.b2 j)).map Rat.cast := by
      ext a b
      rcases a with a | a <;> rcases b with b | b <;> simp [limitMatrix]
    simpa [mapRat, eN] using hN.map_rat (K := L)

end InvariantEllipsoidCert

end StateSpace

end Englib
