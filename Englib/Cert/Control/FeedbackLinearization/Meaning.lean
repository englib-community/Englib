/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.FeedbackLinearization
public import Englib.Control.FeedbackLinearization

/-!
# Feedback-linearization certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFeedbackLin.hasDerivAt`.
* `Cert.VerifiedFeedbackLin.decay`.
-/

@[expose] public section

open Englib.Run Englib.Cert Matrix Englib.StateSpace Englib.MvPoly

namespace Englib.Cert

/-- Along every motion under `u = α(x) + β(x) v(t)`, `d/dt T(x(t)) = A T(x(t)) + B v(t)`. -/
theorem VerifiedFeedbackLin.hasDerivAt (V : VerifiedFeedbackLin) {x : ℝ → Fin V.n → ℝ}
    {v : ℝ → Fin V.m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (fun i => ev (V.c.f i) (env (x t)) + ∑ j, ev (V.c.g i j) (env (x t)) *
      (ev (V.c.α j) (env (x t)) + ∑ k, ev (V.c.β j k) (env (x t)) * v t k)) t) :
    HasDerivAt (fun s l => ev (V.c.T l) (env (x s)))
      ((V.c.Am.map (↑)) *ᵥ (fun l => ev (V.c.T l) (env (x t))) + (V.c.Bm.map (↑)) *ᵥ v t) t :=
  V.valid.hasDerivAt hx

/-- The closed-loop certificate the checker accepts (`closed`), in the model's words, for
`decay`. -/
theorem VerifiedFeedbackLin.closed_valid (V : VerifiedFeedbackLin) {K : Fin V.m → Fin V.r → ℚ}
    {L : CTLyapunovCertQ (Fin V.r)} (h : L.Valid (MatQ.add V.c.A (MatQ.mul V.c.B K))) :
    L.toCert.Valid (V.c.Am + V.c.Bm * MatQ.asMat K) := by
  have := CTLyapunovCertQ.valid_iff.1 h
  simpa only [MatQ.add_eq, MatQ.mul_eq] using this

/-- With the closed loop `v = K T(x)` and its Lyapunov certificate, `z(t) = T(x(t))` decays:
`V(z(t)) ≤ e^{−2α(t−s)} V(z(s))`. -/
theorem VerifiedFeedbackLin.decay (V : VerifiedFeedbackLin) {K : Matrix (Fin V.m) (Fin V.r) ℚ}
    {L : CTLyapunovCert (Fin V.r) ℚ} (hL : L.Valid (V.c.Am + V.c.Bm * K)) {x : ℝ → Fin V.n → ℝ}
    (hx : ∀ t, HasDerivAt x (fun i => ev (V.c.f i) (env (x t)) + ∑ j, ev (V.c.g i j) (env (x t)) *
      (ev (V.c.α j) (env (x t)) + ∑ k, ev (V.c.β j k) (env (x t)) *
        ((K.map (↑)) *ᵥ (fun l => ev (V.c.T l) (env (x t)))) k)) t)
    {s t : ℝ} (hst : s ≤ t) :
    quadForm (L.P.map (↑)) (fun l => ev (V.c.T l) (env (x t))) ≤
      Real.exp (-(2 * (L.alpha : ℝ)) * (t - s)) *
        quadForm (L.P.map (↑)) (fun l => ev (V.c.T l) (env (x s))) :=
  V.valid.decay hL hx hst

end Englib.Cert
