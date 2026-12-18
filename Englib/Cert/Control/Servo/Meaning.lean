/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.Servo
public import Englib.Control.Servo

/-!
# Servo certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedServo.limit_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert Matrix Englib.StateSpace

namespace Englib.Cert

/-- The checker's `appendQ` is Mathlib's `Fin.append`. -/
theorem appendQ_eq {m q : ℕ} (u : Fin m → ℚ) (v : Fin q → ℚ) : appendQ u v = Fin.append u v := by
  funext j
  induction j using Fin.addCases <;> simp [appendQ]

/-- `[B E] (δ, d) = B δ + E d`, with the inputs side by side. -/
theorem append_mulVec_append {n m q : ℕ} (B : Fin n → Fin m → ℚ) (E : Fin n → Fin q → ℚ)
    (δ : Fin m → ℚ) (d : Fin q → ℚ) :
    (Matrix.of fun i => Fin.append (B i) (E i)) *ᵥ Fin.append δ d =
      MatQ.asMat B *ᵥ δ + MatQ.asMat E *ᵥ d := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- `|(δ, d)|² = |δ|² + |d|²`, with the inputs side by side. -/
theorem append_dotProduct_append {m q : ℕ} (δ : Fin m → ℚ) (d : Fin q → ℚ) :
    Fin.append δ d ⬝ᵥ Fin.append δ d = δ ⬝ᵥ δ + d ⬝ᵥ d := by
  simp [dotProduct, Fin.sum_univ_add]

/-- **Every limit on the error holds at every step**: for every planned motion `r` of the model
with its feedforward `u_ff`, every feedforward error `δ` and load `d` with `|δ|² + |d|² ≤ μ`,
and an error that starts in the ellipsoid. -/
theorem VerifiedServo.limit_le (V : VerifiedServo) {x r : ℕ → Fin V.n → ℚ}
    {uff dff : ℕ → Fin V.m → ℚ} {d : ℕ → Fin V.q → ℚ}
    (hr : ∀ k, r (k + 1) = MatQ.asMat V.A *ᵥ r k + MatQ.asMat V.B *ᵥ uff k)
    (hx : ∀ k, x (k + 1) = MatQ.asMat V.A *ᵥ x k +
      MatQ.asMat V.B *ᵥ (uff k + dff k + MatQ.asMat V.F *ᵥ (x k - r k)) + MatQ.asMat V.E *ᵥ d k)
    (h0 : quadForm (MatQ.asMat V.cert.P) (x 0 - r 0) ≤ 1)
    (hmu : ∀ k, dff k ⬝ᵥ dff k + d k ⬝ᵥ d k ≤ V.cert.mu) (j : Fin V.p) (k : ℕ) :
    (V.cert.H j ⬝ᵥ (x k - r k)) ^ 2 ≤ V.cert.b2 j := by
  have hc := InvariantEllipsoidCertQ.valid_iff.1 V.valid
  have e : (servoErrorQ V.A V.B V.E V.F).toDLTI = servoError (MatQ.asMat V.A) (MatQ.asMat V.B)
      (MatQ.asMat V.F) (Matrix.of fun i => Fin.append (V.B i) (V.E i)) := by
    simp only [servoErrorQ, DLTIQ.toDLTI, servoError, MatQ.add_eq, appendQ_eq]
    rfl
  rw [e] at hc
  exact servo_limit_le _ _ (MatQ.asMat V.E) _ _ hc (w := fun k => Fin.append (dff k) (d k)) hr
    hx (fun k => append_mulVec_append V.B V.E (dff k) (d k)) h0
    (fun k => by rw [append_dotProduct_append]; exact hmu k) j k

end Englib.Cert
