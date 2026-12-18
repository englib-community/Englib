/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.ResponseTime
public import Englib.Control.ResponseTime

/-!
# Response-time certificates: what they mean

The theorem about verified `response-time-jitter` certificates (`Englib.Cert.Control.ResponseTime`)
that needs Mathlib. The checker's certificate over `Rat` is the model's
(`SwitchedLyapunovCertQ.valid_iff`), its loop is `StateSpace.jitterLoop`
(`ResponseTime.jitterLoopQ_eq`) and its number of modes is `⌈R / h⌉`
(`ResponseTime.delaySamplesQ_eq`), so the model's theorem holds for it. Matrices are the
checker's functions seen as Mathlib's (`MatQ.asMat`).

## Main statements

* `Cert.VerifiedResponseTime.sq_le`: every state from step `D` on decays as `ρᵏ`, for every
  sequence of response times in `(0, R]`.
-/

@[expose] public section

namespace Englib.Cert

open Englib.Run Englib.Cert Matrix

/-- `ResponseTime.responseTime_sq_le` with the number of modes `D` given as any number equal to
`⌈R / h⌉`. -/
private theorem responseTime_sq_le' {n m D : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    {B : Matrix (Fin n) (Fin m) ℚ} {Kg : Matrix (Fin m) (Fin n) ℚ} {h R : ℚ} (hh : 0 < h)
    (hD : D = ResponseTime.delaySamples h R)
    {c : StateSpace.SwitchedLyapunovCert (Fin D) (Fin n ⊕ Fin D × Fin m) ℚ}
    (hc : c.Valid (StateSpace.jitterLoop A B Kg D)) {r : ℕ → ℚ}
    (hr : ∀ k, 0 < r k ∧ r k ≤ R) {x : ℕ → Fin n → ℚ}
    (hx : ∀ t, D ≤ t → x (t + 1) = A *ᵥ x t +
      B *ᵥ (Kg *ᵥ x (ResponseTime.held (fun k => ResponseTime.delaySamples h (r k)) t)))
    (k : ℕ) (i : Fin n) :
    x (k + D) i ^ 2 ≤ c.rho ^ k * quadForm c.P (StateSpace.jitterState Kg D x 0) / c.eps := by
  subst hD
  exact ResponseTime.responseTime_sq_le hh hc hr hx k i

/-- **Stable for every sequence of response times**: if every response time is in `(0, R]` and
the actuator applies the latest command ready at each sample, every state from step
`D = ⌈R / h⌉` on obeys `x[k+D]ᵢ² ≤ ρᵏ V(z[0]) / ε`. -/
theorem VerifiedResponseTime.sq_le (V : VerifiedResponseTime) {r : ℕ → ℚ}
    (hr : ∀ k, 0 < r k ∧ r k ≤ V.R) {x : ℕ → Fin V.n → ℚ}
    (hx : ∀ t, ResponseTime.delaySamplesQ V.h V.R ≤ t → x (t + 1) = MatQ.asMat V.A *ᵥ x t +
      MatQ.asMat V.B *ᵥ (MatQ.asMat V.K *ᵥ
        x (ResponseTime.held (fun k => ResponseTime.delaySamples V.h (r k)) t)))
    (k : ℕ) (i : Fin V.n) :
    x (k + ResponseTime.delaySamplesQ V.h V.R) i ^ 2 ≤ V.cert.rho ^ k *
      quadForm (MatQ.asMat V.cert.P)
        (StateSpace.jitterState (MatQ.asMat V.K) (ResponseTime.delaySamplesQ V.h V.R) x 0) /
        V.cert.eps := by
  have hv := SwitchedLyapunovCertQ.valid_iff.1 V.valid
  simp only [ResponseTime.jitterLoopQ_eq] at hv
  exact responseTime_sq_le' V.hh (ResponseTime.delaySamplesQ_eq V.h V.R) hv hr hx k i

end Englib.Cert
