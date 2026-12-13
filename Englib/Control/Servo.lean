/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Englib.Control.InvariantEllipsoid

/-!
# Position control: how far a servo can lag its reference

A servo moves an axis (a motor, a robot joint, a machine-tool slide) along a planned motion,
such as the trapezoidal move of `Englib.Control.MotionProfile`. The planned motion `r[k]` is a
motion of the model, with the command `u_ff[k]` that produces it (feedforward):
`r[k+1] = A r[k] + B u_ff[k]`. The controller adds a correction from the error:

`u[k] = u_ff[k] + δ[k] + F (x[k] − r[k])`,

where `δ[k]` is the error of the feedforward (friction or inertia not known exactly), and the
real axis also takes a load `d[k]`: `x[k+1] = A x[k] + B u[k] + E d[k]`.

Whatever the planned motion, the **error** `e = x − r` then follows the closed loop
`e[k+1] = (A + B F) e[k] + B δ[k] + E d[k]` (`servo_error_eq`): the reference drops out. So an
invariant ellipsoid of this error system (`Englib.Control.InvariantEllipsoid`) bounds the
**following error** and the correction `F e` of the command at every step, **for every planned
motion that the model can follow**, every load and every feedforward error within their
bound (`servo_limit_le`).

## Main definitions

* `servoError A B F Bw`: the error system `e⁺ = (A + B F) e + Bw w`.

## Main statements

* `servo_error_eq`: the error is the trajectory of the error system, with any input matrix
  `Bw` and input `w[k]` such that `Bw w[k] = B δ[k] + E d[k]`.
* `servo_limit_le`: with a valid invariant-ellipsoid certificate of the error system, an error
  that starts in the ellipsoid, and `|w[k]|² ≤ μ`, every limit `(h_j · (x[k] − r[k]))² ≤ b_j²`
  holds at every step.

## Implementation notes

The plant is the linear model `A`, `B`, `E`; saturation of the motor is excluded by putting a
limit on the command (feedforward plus the bound on `F e`). The planned motion must be a motion
of the same model (`r[k+1] = A r[k] + B u_ff[k]`); a planned motion that the model cannot
follow exactly adds its mismatch to `δ`.

## Tags

servo, position control, following error, tracking, feedforward, motion control

## Summary

- Contents: position control: a servo follows a planned motion of its model with feedforward and a
  correction `F (x − r)`, under loads and feedforward errors
- Results: **the reference drops out of the error** (`e⁺ = (A + BF) e + B δ + E d`); with an
  invariant ellipsoid, **the following error and the correction stay within their limits at every
  step, for every planned motion**

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix

namespace Englib

namespace StateSpace

variable {K : Type} [Field K]
variable {σ ι δ ω : Type} [Fintype σ] [Fintype ι] [Fintype δ] [Fintype ω]

/-- The error system of a servo: `e[k+1] = (A + B F) e[k] + Bw w[k]` (outputs unused). -/
def servoError (A : Matrix σ σ K) (B : Matrix σ ι K) (F : Matrix ι σ K) (Bw : Matrix σ ω K) :
    StateSpace K σ ω ω :=
  ⟨A + B * F, Bw, 0, 0⟩

/-- **The reference drops out of the error**: if the planned motion is a motion of the model
(`r[k+1] = A r[k] + B u_ff[k]`) and the axis follows
`x[k+1] = A x[k] + B (u_ff[k] + δ[k] + F (x[k] − r[k])) + E d[k]`, then `x[k] − r[k]` is the
trajectory of the error system from `x[0] − r[0]`, with any `Bw`, `w` such that
`Bw w[k] = B δ[k] + E d[k]`. -/
theorem servo_error_eq (A : Matrix σ σ K) (B : Matrix σ ι K) (E : Matrix σ δ K)
    (F : Matrix ι σ K) (Bw : Matrix σ ω K) {x r : ℕ → σ → K} {uff dff : ℕ → ι → K}
    {d : ℕ → δ → K} {w : ℕ → ω → K}
    (hr : ∀ k, r (k + 1) = A *ᵥ r k + B *ᵥ uff k)
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ (uff k + dff k + F *ᵥ (x k - r k)) + E *ᵥ d k)
    (hw : ∀ k, Bw *ᵥ w k = B *ᵥ dff k + E *ᵥ d k) (k : ℕ) :
    x k - r k = (servoError A B F Bw).traj (x 0 - r 0) w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [traj_succ, ← ih, step, hx, hr]
    simp only [servoError, hw, add_mulVec, mulVec_add, ← mulVec_mulVec, mulVec_sub]
    abel

variable [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] [DecidableEq ω]
variable {β : Type}

/-- **Following error and command correction at every step**: with a valid invariant-ellipsoid
certificate of the error system, an error that starts in the ellipsoid and inputs with
`|w[k]|² ≤ μ` at every step, every limit `(h_j · (x[k] − r[k]))² ≤ b_j²` holds for every `k`,
for every planned motion of the model. -/
theorem servo_limit_le (A : Matrix σ σ K) (B : Matrix σ ι K) (E : Matrix σ δ K)
    (F : Matrix ι σ K) (Bw : Matrix σ ω K) {c : InvariantEllipsoidCert σ ω β K}
    (hc : c.Valid (servoError A B F Bw)) {x r : ℕ → σ → K} {uff dff : ℕ → ι → K}
    {d : ℕ → δ → K} {w : ℕ → ω → K}
    (hr : ∀ k, r (k + 1) = A *ᵥ r k + B *ᵥ uff k)
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ (uff k + dff k + F *ᵥ (x k - r k)) + E *ᵥ d k)
    (hw : ∀ k, Bw *ᵥ w k = B *ᵥ dff k + E *ᵥ d k) (h0 : quadForm c.P (x 0 - r 0) ≤ 1)
    (hmu : ∀ k, w k ⬝ᵥ w k ≤ c.mu) (j : β) (k : ℕ) :
    (c.H j ⬝ᵥ (x k - r k)) ^ 2 ≤ c.b2 j := by
  rw [servo_error_eq A B E F Bw hr hx hw k]
  exact hc.limit_le h0 hmu j k

/-- `servo_limit_le` with the inputs side by side, `w[k] = (δ[k], d[k])` and `Bw = [B E]`: the
limits hold when `|δ[k]|² + |d[k]|² ≤ μ` at every step. -/
theorem servo_limit_le_fromCols [DecidableEq ι] [DecidableEq δ]
    (A : Matrix σ σ K) (B : Matrix σ ι K) (E : Matrix σ δ K) (F : Matrix ι σ K)
    {c : InvariantEllipsoidCert σ (ι ⊕ δ) β K} (hc : c.Valid (servoError A B F (fromCols B E)))
    {x r : ℕ → σ → K} {uff dff : ℕ → ι → K} {d : ℕ → δ → K}
    (hr : ∀ k, r (k + 1) = A *ᵥ r k + B *ᵥ uff k)
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ (uff k + dff k + F *ᵥ (x k - r k)) + E *ᵥ d k)
    (h0 : quadForm c.P (x 0 - r 0) ≤ 1) (hmu : ∀ k, dff k ⬝ᵥ dff k + d k ⬝ᵥ d k ≤ c.mu)
    (j : β) (k : ℕ) :
    (c.H j ⬝ᵥ (x k - r k)) ^ 2 ≤ c.b2 j :=
  servo_limit_le A B E F (fromCols B E) hc (w := fun k => Sum.elim (dff k) (d k)) hr hx
    (fun k => fromCols_mulVec_sumElim B E (dff k) (d k)) h0
    (fun k => by rw [sumElim_dotProduct_sumElim]; exact hmu k) j k

end StateSpace

end Englib
